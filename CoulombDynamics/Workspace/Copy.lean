module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Workspace.Network

/-!
# Wiring, constants and coherent copy-out

A source may be read repeatedly. Each destination is addressed exactly
once. There is no classical inspection of a wire during execution.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace

open Execution

variable {I O S : Type}

inductive Source (I : Type)
  | wire (i : I)
  | literal (b : Bit)

def Source.read (x : Bits I) : Source I → Bit
  | .wire i => x i
  | .literal b => b

def Source.emit (j : O) : Source I → Instruction (I ⊕ O ⊕ S)
  | .wire i => .two (.inr (.inl j)) (.inl i) (by simp) 1 notPulse
  | .literal b => .one (.inr (.inl j)) (if b = 0 then phasePulse 0 else notPulse)

def Source.emit_labelled (a : Source I) (j : O) :
    Pulse.Label 1 (a.emit (S:=S) j).pulse := by
  cases a with
  | wire i => exact Pulse.Label.flip _
  | literal b =>
    simp only [emit]
    split
    · exact Pulse.Label.phase (Uniform.Fraction.fits_literal 0 (Nat.zero_le _)) (by simp)
    · exact Pulse.Label.flip _

theorem Source.emit_printable (a : Source I) (j : O) :
    Pulse.Printable 1 (a.emit (S:=S) j).pulse := by
  cases a with
  | wire i => exact Pulse.Printable.flip _
  | literal b =>
    simp only [emit]
    split
    · exact Pulse.Printable.phase (Uniform.Height.zero _)
    · exact Pulse.Printable.flip _

theorem bit_involution (x y : Bit) : x + y + y = x := by fin_cases x <;> fin_cases y <;> rfl

theorem bit_flip_add (x : Bit) : flipBit x = x + 1 := by fin_cases x <;> rfl

variable [DecidableEq O]

theorem update_triple (x : Bits I) (y : Bits O) (g : Bits S) (j : O) (v : Bit)
    [DecidableEq I] [DecidableEq S] :
    Function.update (triple x y g) (.inr (.inl j)) v = triple x (Function.update y j v) g := by
  funext i
  rcases i with i|k|s
  · rw [Function.update_of_ne (by simp)]
    rfl
  · by_cases h : k = j
    · subst k
      rw [Function.update_self]
      exact (Function.update_self j v y).symm
    · rw [Function.update_of_ne (by simpa using h)]
      exact (Function.update_of_ne h v y).symm
  · rw [Function.update_of_ne (by simp)]
    rfl

variable [Fintype I] [DecidableEq I] [Fintype O] [Address O] [Fintype S] [DecidableEq S]

omit [Address O] in
theorem Source.sends (a : Source I) (j : O) (x : Bits I) (y : Bits O) (g : Bits S) :
    Sends [(a.emit j).gate] (triple x y g)
      (triple x (Function.update y j (y j + a.read x)) g) := by
  let t : I ⊕ O ⊕ S := .inr (.inl j)
  cases a with
  | wire i =>
    have h := binary_not t (.inl i) (by simp [t]) 1 (triple x y g)
    change Sends _ _ (if x i = 1 then Function.update _ t (flipBit (y j)) else _) at h
    by_cases hb : x i = 1
    · simp only [ite_eq_left hb, t, update_triple, bit_flip_add] at h
      simpa only [Source.read, hb] using! h
    · have hx : x i = 0 := by
        revert hb
        generalize x i = b
        fin_cases b <;> decide
      rw [ite_eq_right hb] at h
      simpa only [Source.read, hx, add_zero, Function.update_eq_self] using! h
  | literal b =>
    fin_cases b
    · have h := unary_phase t 0 (triple x y g)
      simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, ite_self,
        SendsPhase, one_smul] at h
      change Sends _ _ (triple x (Function.update y j (y j + 0)) g)
      rw [add_zero, Function.update_eq_self]
      exact h
    · have h := unary_not t (triple x y g)
      change Sends _ _ (Function.update _ t (flipBit (y j))) at h
      rw [bit_flip_add] at h
      unfold t at h
      rw [update_triple] at h
      exact h

def loadList (f : O → Source I) (l : List O) : Code (I ⊕ O ⊕ S) :=
  l.map fun j => (f j).emit j

omit [Address O] in
theorem loadList_sends (f : O → Source I) (l : List O) (hl : l.Nodup)
    (x : Bits I) (y : Bits O) (g : Bits S) :
    Sends (Code.compile (loadList f l)) (triple x y g)
      (triple x (fun j => y j + if j ∈ l then (f j).read x else 0) g) := by
  induction l generalizing y with
  | nil =>
    simp [loadList, Sends]
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hl
    let y' := Function.update y i (y i + (f i).read x)
    have he : (fun j => y' j + if j ∈ l then (f j).read x else 0) =
        (fun j => y j + if j ∈ i :: l then (f j).read x else 0) := by
      funext j
      by_cases h : j = i <;> simp [h, y', hi]
    rw [← he]
    exact ((f i).sends i x y g).append (ih hl y')

def load (f : O → Source I) : Code (I ⊕ O ⊕ S) := loadList f (Address.entries _)

omit [DecidableEq O] [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S] in
theorem load_printable (f : O → Source I) : Code.Printable 1 (load (S:=S) f) := by
  intro a ha
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp ha
  exact Source.emit_printable (f j) j

def load_labelled (f : O → Source I) : Code.Labelled 1 (load (S:=S) f) :=
  ⟨(Address.entries _).map (fun j => ⟨(f j).emit j,Source.emit_labelled (f j) j⟩),
    by rw [List.map_map]; rfl⟩

theorem load_sends (f : O → Source I) (x : Bits I) (y : Bits O) (g : Bits S) :
    Sends (Code.compile (load f)) (triple x y g)
      (triple x (fun j => y j + (f j).read x) g) := by
  simpa [load] using loadList_sends f (Address.entries _) (Address.nodup _) x y g

omit [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S] [DecidableEq O] in
@[simp] theorem load_length (f : O → Source I) :
    (load f : Code (I ⊕ O ⊕ S)).length = Fintype.card O := by
  simp [load, loadList]

namespace Network

def wiring (f : O → Source I) : Network I O where
  Mem := Empty
  run x j := (f j).read x
  body := load f
  labelled := load_labelled f
  correct x := by
    refine ⟨0, ?_⟩
    simpa using load_sends f x 0 (0 : Bits Empty)

def route (f : O → I) : Network I O := wiring (Source.wire ∘ f)
def constant (I : Type) [Fintype I] [DecidableEq I] (b : Bits O) : Network I O :=
  wiring (Source.literal ∘ b)

@[simp] theorem run_route (f : O → I) (x : Bits I) : (route f).run x = x ∘ f := rfl

@[simp] theorem run_constant (b : Bits O) (x : Bits I) : (constant I b).run x = b := rfl

@[simp] theorem cost_wiring (f : O → Source I) : (wiring f).cost = Fintype.card O :=
  load_length _

@[simp] theorem memory_wiring (f : O → Source I) : (wiring f).memory = 0 :=
  (show Fintype.card Empty = 0 from Fintype.card_eq_zero)

@[simp] theorem cost_route (f : O → I) : (route f).cost = Fintype.card O := cost_wiring _

@[simp] theorem memory_route (f : O → I) : (route f).memory = 0 := memory_wiring _

@[simp] theorem cost_constant (b : Bits O) : (constant I b).cost = Fintype.card O :=
  cost_wiring _

@[simp] theorem memory_constant (b : Bits O) : (constant I b).memory = 0 := memory_wiring _

end Network
end CoulombDynamics.Workspace
