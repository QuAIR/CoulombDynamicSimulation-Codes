module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Leaf.PolynomialGrid

/-!
# Logarithmic dependence of the physical registers

The quantum data at a position use the bit lengths of a momentum
coordinate and a spin. The path address includes the full clock, ticket,
roster draw and all shell addresses.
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
open CoulombDynamics.Partition CoulombDynamics.Leaf.Rates
set_option synthInstance.maxSize 2048

open BoundedBy

namespace BoundedBy

variable {X : Type*} {H n m g w q s : X → ℕ} {z : X → FinalTime.Stage}

def record (hm : ∀ x, m x ≤ 2^(H x)) (hg : ∀ x, g x ≤ 2^(H x)) :
    BoundedBy H (fun x => Fintype.card (RecordWires (m x) (g x))) := by
  have hH := input H
  apply ((mul (const 3) (hH.add (const 2))).add hH).mono
  intro x
  rw [card_recordWires]
  apply Nat.add_le_add _ (Nat.clog_le_of_le_pow (hg x))
  apply Nat.mul_le_mul_left
  apply Nat.clog_le_of_le_pow
  rw [pow_add]
  have := hm x
  have hp : 0 < 2^(H x) := by positivity
  omega

def bands (hn : ∀ x, n x ≤ 2^(H x)) (hm : ∀ x, m x ≤ 2^(H x)) :
    BoundedBy H (fun x => bandsNeeded (n x) (m x)) :=
  (add (const 8) (mul (const 3) (input H))).mono fun x =>
    bandsNeeded_budget (by exact_mod_cast hn x) (by exact_mod_cast hm x)

def fields (hn : ∀ x, n x ≤ 2^(H x)) (hm : ∀ x, m x ≤ 2^(H x))
    (hq : BoundedBy H q) :
    BoundedBy H (fun x => Fintype.card (Fields (z x) (m x) (bandsNeeded (n x) (m x)) (q x))) := by
  have hH := input H
  have ha := ((mul (const 2) hq).add (const 18)).add (mul (const 4) hH)
  have hb := hq.add (hq.mul (((mul (const 3) hq).add (const 29)).add (mul (const 7) hH)))
  apply (ha.add hb).mono
  intro x
  have h₁ : (m x : ℝ) ≤ 2^(H x) := by exact_mod_cast hm x
  have h₂ := bandsNeeded_budget (n:=n x) (by exact_mod_cast hn x) h₁
  cases z x with
  | bare =>
    change Fintype.card (Tape.Initial _ _) ≤ _
    rw [Tape.initial_count]
    exact (Tape.initial_le h₁ _).trans (Nat.le_add_right _ _)
  | rotation | central =>
    change Fintype.card (Tape.High _ _ _) ≤ _
    rw [Tape.high_count]
    exact (Tape.high_le h₁ h₂ _).trans (Nat.le_add_left _ _)

def address (hn : ∀ x, n x ≤ 2^(H x)) (hm : ∀ x, m x ≤ 2^(H x))
    (hw : ∀ x, w x ≤ 2^(H x)) (hq : BoundedBy H q) (hs : BoundedBy H s) :
    BoundedBy H (fun x =>
      Fintype.card (Address (z x) (m x) (bandsNeeded (n x) (m x)) (q x) (s x) (w x))) := by
  have hq' := hq.add (const 1)
  apply (((hs.add hq').add (((input H).add (const 1)).mul hq')).add
    (fields (z:=z) hn hm hq)).mono
  intro x
  unfold Rates.Address
  rw [Tape.whole_count]
  exact Tape.whole_le (hw x) _ _ _

end BoundedBy

namespace Precision

def clock (Q H : ℕ) := Q+4+speedBits H
def ticket (Q q : ℕ) := Q+q+8
def internal (Q q H : ℕ) := H+clock Q H+ticket Q q

variable {X : Type*} {H q Q : X → ℕ}

def clock_bound (hQ : BoundedBy H Q) : BoundedBy H (fun x => clock (Q x) (H x)) :=
  (hQ.add (const 4)).add (add (const 31) (mul (const 9) (input H)))

def ticket_bound (hQ : BoundedBy H Q) (hq : BoundedBy H q) :
    BoundedBy H (fun x => ticket (Q x) (q x)) :=
  (hQ.add hq).add (const 8)

def internal_bound (hQ : BoundedBy H Q) (hq : BoundedBy H q) :
    BoundedBy H (fun x => internal (Q x) (q x) (H x)) :=
  ((input H).add (clock_bound hQ)).add (ticket_bound hQ hq)

theorem shape {n m q b w Q H : ℕ} {p : Parameters} {T : ℝ} {r : ScalarSample p T b}
    (hm : m ≤ 2^H) (hr : r.records n ≤ 2^H) (hq : 1 ≤ q) (hq' : q ≤ H)
    (hb : b ≤ H) (hw : w ≤ 2^H) :
    Branch.Shape r n m q w (clock Q H) (ticket Q q) (internal Q q H) := by
  have hh : H ≤ internal Q q H := by unfold internal; omega
  have hu := Nat.pow_le_pow_right (by decide : 0 < 2) hh
  exact ⟨hm.trans hu,hr.trans hu,hq,hq'.trans hh,hb.trans hh,hw.trans hu,
    by unfold internal; omega,by unfold internal; omega⟩

end Precision
end CoulombDynamics.Leaf
