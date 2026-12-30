module

public import CoulombDynamics.Uniform.Stream.FiniteStack

/-!
# Exact execution of every cursor request on sufficiently wide registers
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Uniform.Navigation

open Machine CoulombDynamics.Uniform.Stream CoulombDynamics.Uniform.Stream.Cursor

variable {α : Type} {B w d x r : ℕ} {s : Stream α}

theorem positive (s : Stream α) (B x : ℕ) : 0 < (dispatch B s x).nodes := by
  cases s <;> simp only [dispatch] <;> split_ifs <;>
    simp [close,burst,descend,back] <;> split <;> simp

theorem subcount {g : Unit → Dispatch α} {i j : ℕ}
    (h : (descend B i j g).nodes ≤ d+1) (hj : j ≠ 0) : (g ()).nodes ≤ d := by
  rw [descend,ite_eq_right hj] at h
  exact Nat.le_of_succ_le_succ h

/-- It suffices to know the number of nodes on this particular path.
Unvisited siblings need no storage and are not counted in this bound. -/
theorem visit_safe (hB : 2 ≤ B) (h : (dispatch B s x).nodes ≤ d)
    (hw : B^(d+2) ≤ 2^w) (hx : x ≤ 2^w) :
    Safe B d (visit w B s x) (dispatch B s x) := by
  induction s generalizing d x with
  | leaf p =>
    rw [visit,dispatch]
    split
    · exact stopped hB
    exact burst_safe hB hw hx p
  | append s t hs ht =>
    cases d with
    | zero => exact False.elim ((positive _ _ _).not_ge h)
    | succ d =>
      have hu := (Nat.pow_le_pow_right (show 0 < B by omega)
        (show d+2 ≤ d+1+2 by omega)).trans hw
      have hv := (Nat.div_le_self x B).trans hx
      have hi := (outputs (width_le hB hw) hx (Nat.zero_le _)).1
      simp only [visit,hi,dispatch] at h ⊢
      split_ifs at h ⊢
      · exact stopped hB
      · exact nested_safe hB hw hx _ (dispatch B s)
          (fun hj => hs (subcount h hj) hu hv)
      · exact nested_safe hB hw hx _ (dispatch B t)
          (fun hj => ht (subcount h hj) hu hv)
      exact stopped hB
  | loop n f ih =>
    cases d with
    | zero => exact False.elim ((positive _ _ _).not_ge h)
    | succ d =>
      have hu := (Nat.pow_le_pow_right (show 0 < B by omega)
        (show d+2 ≤ d+1+2 by omega)).trans hw
      have hv := (Nat.div_le_self x B).trans hx
      have hi := (outputs (width_le hB hw) hx (Nat.zero_le _)).1
      simp only [visit,hi,dispatch] at h ⊢
      split_ifs at h ⊢
      · exact stopped hB
      next he =>
        let i : Fin n := ⟨x%B-1,he⟩
        exact nested_safe hB hw hx _ (dispatch B (f i))
          (fun hj => ih i (subcount h hj) hu hv)
      exact stopped hB

/-- These bounds include all live stack frames on the return path.
Only the numerical part of a frame is counted here. -/
def steps (q : Result α) := q.ticks * instructions program 1

def scratch (w : ℕ) (q : Result α) := q.frames * storage program w

theorem time_limit {q : Result α} {e : Dispatch α} (h : Safe B d q e) :
    steps q ≤ e.access * factor program := by
  have hu : instructions program 1 ≤ factor program := by
    simpa only [mul_one] using (Machine.costs program 1 0).1
  exact Nat.mul_le_mul (h.count.trans (Nat.le_add_right _ _)) hu

theorem space_limit {q : Result α} {e : Dispatch α} (h : Safe B d q e) (w : ℕ) :
    scratch w q ≤ (d+1)*(factor program*(w+1)) :=
  Nat.mul_le_mul h.stack (Machine.costs program 1 w).2

end CoulombDynamics.Uniform.Navigation
