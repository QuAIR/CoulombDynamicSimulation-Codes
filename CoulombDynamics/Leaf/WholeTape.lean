module

public import CoulombDynamics.Leaf.WritePacket

/-!
# Ticket and group fields of a complete address

A typed binary layout carries the ticket, the support size,
the draw and the inner path, in that order.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator

open CoulombDynamics.Model CoulombDynamics.Frame
open scoped Classical


open CoulombDynamics.Execution CoulombDynamics.Workspace CoulombDynamics.Leaf.Formula
namespace Tape
variable {X : Type*} {I A B α β : Type} {E : X → I → ℤ}
  {a b m J q k H : ℕ}


variable {z : FinalTime.Stage} {w s : ℕ} {j : X → Fin (2^s)}
  {x : X → GroupPaths w q (Rates.Inner z m J q)}

def Parsed (E : X → I → ℤ) (a : ℕ) (z : FinalTime.Stage)
    (j : X → Fin (2^s)) (x : X → GroupPaths w q (Rates.Inner z m J q)) :=
  Bus E a (fun t => (Rates.parse z m J q s w).symm (j t,x t))

theorem draw_eq (w q : ℕ) : drawSize w q = 2^(Nat.clog 2 (w+1)*(q+1)) :=
  (pow_mul _ _ _).symm

def draw_word {v : X → Draw w q}
    (h : Bus E a (fun t => (draw w q).symm (v t))) :
    NatField E (Formula.wordCost (Nat.clog 2 (w+1)*(q+1)) a) (fun t => (v t).val) := by
  refine h.word.congr ?_
  intro t
  exact congrArg Fin.val ((draw w q).apply_symm_apply _)

namespace Parsed

def parts (h : Parsed E a z j x) :
    Bus E a (fun t => finFunctionFinEquiv.symm (j t)) ×
    Bus E a (fun t => (integer (q+1)).symm (x t).1) ×
    Bus E a (fun t => (draw w q).symm (x t).2.1) ×
    Bus E a (fun t => (Rates.read z m J q).symm (x t).2.2) := by
  obtain ⟨h₁,h₂⟩ := pair_bus.mp h
  obtain ⟨h₃,h₄⟩ := pair_bus.mp h₂
  exact ⟨h₁,h₃,pair_bus.mp h₄⟩

def ticket (h : Parsed E a z j x) :
    NatField E (Formula.wordCost s a) (fun t => (j t).val) :=
  h.parts.1.word.congr (fun _ => congrArg Fin.val (finFunctionFinEquiv.apply_symm_apply _))

def packet (h : Parsed E a z j x) (hb : Bounds m J q H) :
    Extracted E (readCost H a) (fun t => Packet.unpack z (x t).2.2) :=
  extract hb h.parts.2.2.2

def requestCost (H q a b : ℕ) :=
  Formula.wordCost H a + Formula.wordCost (H*(q+1)) a + (H*(q+1)+1)+b

def request {W f : X → ℕ} (h : Parsed E a z j x)
    (hq : Nat.clog 2 (q+1) ≤ H) (hw : Nat.clog 2 (w+1) ≤ H)
    (hW : NatField E b W) (hf : NatField E b f) :
    Request.Encoded E (requestCost H q a b) (fun t => Rates.request (x t)) W f := by
  have hd := (draw_word h.parts.2.2.1).mono (show _ ≤ Formula.wordCost (H*(q+1)) a by
    unfold Formula.wordCost; gcongr)
  have hs := NatField.bounded E (drawSize w q) (show _ ≤ 2^(H*(q+1)) by
    rw [draw_eq]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hw))
  unfold requestCost
  exact ⟨(integer_bus hq h.parts.2.1).mono (by omega),hd.mono (by omega),
    hs.mono (by omega),hW.mono (by omega),hf.mono (by omega)⟩

def update {r : X → Reel m} (h : Parsed E a z j x) (hb : Bounds m J q H)
    (hq : 1 ≤ q) (hr : OnReel E b q r) :
    Parsed E (writeCost H a b) z j (fun t => (Rates.request (x t)).address
      ((Packet.unpack z (x t).2.2).view z) (r t)) := by
  obtain ⟨ht,hn,hd,hx⟩ := h.parts
  have he : a ≤ writeCost H a b := Nat.le_add_right _ _
  exact pair_bus.mpr ⟨ht.mono he,pair_bus.mpr ⟨hn.mono he,
    pair_bus.mpr ⟨hd.mono he,write hb hq hx hr⟩⟩⟩

end Parsed

end Tape
end CoulombDynamics.Leaf
