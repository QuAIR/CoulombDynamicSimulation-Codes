module

public import CoulombDynamics.Workspace.Borrow.TableAccess

/-!
# Restoring the original coarse-charge column

A reverse sweep recovers every input cell in place. At step k both
entries of the adjacent difference have their pre-sweep values.
The case of an empty source list takes no steps.
-/

@[expose] public section
namespace CoulombDynamics.Workspace.Borrow.Lookup.ReadCursor.Overlay

open Model Execution
open CoulombDynamics.Uniform.Machine
open CoulombDynamics.Frame (ScalarSample)

variable {s k w n b Q : ℕ} {p : Parameters} {T : ℝ}

def reverseStep (w : ℕ) (z : ℕ × Bank s) :=
  let j := z.1
  let y := z.2
  (j+1,if hi : j < s then
    let i : Fin s := ⟨s-1-j,by omega⟩
    Function.update y i (lookup w y i)
  else y)

def old (w : ℕ) (y : Bank s) (k : ℕ) : Bank s :=
  fun i => if i.val+k < s then y i else lookup w y i

theorem prior_eq (w : ℕ) (y : Bank s) (i : Fin s) (hi : i.val+k < s) :
    lookup w (old w y k) i = lookup w y i := by
  have hc : column (old w y k) i.val = column y i.val := by
    cases hv : i.val with
    | zero => rfl
    | succ j =>
      have hj : j < s := by omega
      simp only [column,dite_eq_left hj,old,ite_eq_left (show j+k < s by omega)]
  rw [lookup,lookup,hc]
  exact congrArg (pairTick recover w (column y i.val)) (ite_eq_left hi)

theorem reverse_eq (w : ℕ) (y : Bank s) (hk : k ≤ s) :
    (reverseStep w)^[k] (0,y) = (k,old w y k) := by
  induction k with
  | zero =>
    change ((0,y) : ℕ × Bank s) = (0,old w y 0)
    congr 1
    funext j
    simp [old,j.isLt]
  | succ k ih =>
    rw [Function.iterate_succ_apply',ih (by omega),reverseStep]
    let i : Fin s := ⟨s-1-k,by omega⟩
    have hi : i.val+k < s := by change s-1-k+k < s; omega
    simp only [dite_eq_left (show k < s from hk)]
    rw [prior_eq w y i hi]
    congr 1
    funext j
    by_cases h : j = i
    · subst j
      change Function.update (old w y k) i (lookup w y i) i = _
      rw [Function.update_self]
      simp only [old,ite_eq_right (show ¬ i.val+(k+1) < s by change ¬ s-1-k+(k+1) < s; omega)]
    change Function.update (old w y k) i (lookup w y i) j = _
    rw [Function.update_of_ne h]
    have hj : j.val ≠ s-1-k := fun he => h (Fin.ext he)
    simp only [old,show j.val+(k+1)<s ↔ j.val+k<s by omega]

def reset (w : ℕ) (y : Bank s) := ((reverseStep w)^[s] (0,y)).2

theorem restored (r : ScalarSample p T b) (h : 2*r.records n ≤ 2^Q) :
    reset Q (slots r Q) = raw r := by
  rw [reset,reverse_eq _ _ le_rfl]
  funext i
  simp only [old,ite_eq_right (show ¬ i.val+p.sources < p.sources by omega),values r h]

theorem peak (r : ScalarSample p T b) (h : 2*r.records n ≤ 2^Q) (hk : k ≤ p.sources) :
    ((reverseStep Q)^[k] (0,slots r Q)).1 ≤ 2^Q ∧
    ∀ i, ((reverseStep Q)^[k] (0,slots r Q)).2 i ≤ 2^Q := by
  have hs := (sizes r h).1
  have hb := scan_bound (x:=raw r) (fun _ => rfl) (sizes r h).2.2 hs
  rw [reverse_eq _ _ hk]
  refine ⟨hk.trans hs,?_⟩
  intro i
  dsimp only [old]
  split
  · exact (hb _ le_rfl).2 _
  rw [values r h]
  exact (hb 0 (Nat.zero_le _)).2 i

def resetTime (s : ℕ) := instructions recover s + 4*s

theorem reset_cost (s : ℕ) : resetTime s ≤ (factor recover+4)*s := by
  rw [resetTime,Nat.add_mul]
  exact Nat.add_le_add_right (costs recover s 0).1 _

end CoulombDynamics.Workspace.Borrow.Lookup.ReadCursor.Overlay
