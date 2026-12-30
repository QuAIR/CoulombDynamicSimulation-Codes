module

public import CoulombDynamics.Uniform.Stream.BankRates
public import CoulombDynamics.Uniform.Stream.ClockClustered

/-!
# Joint charges for the clock and both fixed-point fields

The ledger counts all traversal events including empty ones. Rendering
adds one visit to every marked symbol plus the bank charges only for
physical gates. For a cluster, all additional markers and phase gates
are accounted for even though the clock runs once per period.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Uniform.Clock

open Execution Model Returns Returns.Streaming
open Rotation
open Rotation.Interpreter.Bank (work footprint)
open Stream.Cursor

variable {W : Type} {p r s : Overhead} {n m K L : ℕ} {P : Parameters} {T : ℝ}
    {l : Timeline W} {t : List (Option (Source W))}

def tapes (b : ℕ) (t : List (Option (Source W))) :=
  t.length + ((t.filterMap id).map (Interpreter.Bank.bill b)).sum

def tariff (r s : Overhead) : Overhead :=
  portFee r + (s+1)*(work (Interpreter.precision s) (charge r)+1)

def storage (r s : Overhead) (C : ℕ) : Overhead :=
  portSpace r C + footprint (Interpreter.precision s) (charge r)

theorem tape_bill (h : ∀ x ∈ t, Allowed (charge r L) x) (s : Overhead) :
    tapes (FinalTime.operationBits s L+1) t ≤
      t.length * (work (Interpreter.precision s) (charge r) L + 1) := by
  have hs : ∀ i ∈ t.filterMap id, Admitted (charge r L) i := by
    intro i hi
    obtain ⟨x,hx,hx'⟩ := List.mem_filterMap.mp hi
    exact h x hx i hx'
  have he := Interpreter.Bank.bill_sum hs (FinalTime.operationBits s L+1)
  rw [tapes,Nat.mul_succ,Nat.add_comm t.length]
  exact Nat.add_le_add_right (he.trans (Nat.mul_le_mul_right _ (List.length_filterMap_le _ _))) _

theorem markers_le (ht : 0 ≤ T) (hd : t.map (Option.map interpret) = marked l)
    (hg : (l.word.length:ℝ) ≤ returnBound (s L) n m K P T)
    (hc : l.length ≤ K*n) : (t.length:ℝ) ≤ returnBound (s L+1) n m K P T := by
  have hh := congrArg List.length hd
  rw [List.length_map,length_marked] at hh
  have h₁ : (l.length:ℝ) ≤ K*(n:ℝ) := by exact_mod_cast hc
  have h₂ := mul_nonneg (Nat.cast_nonneg (α:=ℝ) n)
    (mul_nonneg ht (rate_nonneg n m P))
  rw [hh,Nat.cast_add]
  unfold returnBound at hg ⊢
  push_cast
  linarith

theorem combined (ht : 0 ≤ T) (hd : t.map (Option.map interpret) = marked l)
    (ha : ∀ x ∈ t, Allowed (charge r L) x)
    (hg : (l.word.length:ℝ) ≤ returnBound (s L) n m K P T)
    (hc : l.length ≤ K*n) {j : ℕ}
    (hj : (j:ℝ) ≤ returnBound (portFee r L) n m K P T) :
    ((j + tapes (FinalTime.operationBits s L + 1) t:ℕ):ℝ) ≤
      returnBound (tariff r s L) n m K P T := by
  have h := markers_le (s:=s) ht hd hg hc
  let x := work (Interpreter.precision s) (charge r) L
  have h' : (tapes (FinalTime.operationBits s L+1) t:ℝ) ≤ (t.length:ℝ)*(x+1:ℝ) := by
    exact_mod_cast tape_bill ha s
  have hs := h'.trans (mul_le_mul_of_nonneg_right h (by positivity))
  rw [Nat.cast_add]
  refine (add_le_add hj hs).trans_eq ?_
  rw [show tariff r s L = portFee r L + (s L+1)*(x+1) from rfl]
  unfold returnBound
  push_cast
  ring

end CoulombDynamics.Uniform.Clock
