module

public import CoulombDynamics.Workspace.Borrow.ReadCursor

/-!
# Cost and correctness of the source controller

The search uses `w` reads, then a final read recovers the local
copy index by subtraction. The price includes the two register banks
and the expression stack, and counts one access per external word.
-/

@[expose] public section
namespace CoulombDynamics.Workspace.Borrow.Lookup.ReadCursor

open CoulombDynamics.Uniform.Machine

variable {table : ℕ → ℕ} {s w x a j : ℕ}

def input (s w x : ℕ) := state s x w 0 0

def snapshot (s w : ℕ) (table : ℕ → ℕ) (x k : ℕ) :=
  (round table w)^[k] (input s w x)

def output (s w : ℕ) (table : ℕ → ℕ) : ℕ → Option (ℕ × ℕ)
  | 0 => none
  | x+1 =>
    let v := snapshot s w table x w
    let z := exec finish w (read table .answer v)
    some (z .answer,z .target)

theorem initial (hs : s ≤ 2^w) (hx : x ≤ 2^w) : Good s x w 0 w :=
  ⟨hs,hx,Nat.zero_le _,by simp⟩

theorem last (hr : Range s w table) (h : Good s x 0 a w) :
    exec finish w (read table .answer (state s x 0 a 0)) =
      state s (x-table a) 0 a (table a) := by
  have he : read table .answer (state s x 0 a 0) = state s x 0 a (table a) := by
    funext i
    cases i <;> rfl
  rw [he,exec,tick_eq _ (h.banks (hr _ h.answer))]
  funext i
  cases i <;> rfl

theorem output_eq (hr : Range s w table) (hs : s ≤ 2^w) (hj : j ≤ 2^w) :
    output s w table j = coordinates s w table j := by
  cases j with
  | zero => rfl
  | succ x =>
    obtain ⟨he,h⟩ := run hr (initial hs (Nat.le_of_succ_le hj))
    simp only [output,coordinates,snapshot,input,he,last hr h]
    rfl

/-- The index of every external read. Index `w` is the final read. -/
def address (s w : ℕ) (table : ℕ → ℕ) (x k : ℕ) : ℕ :=
  let v := snapshot s w table x k
  if k < w then exec request w v .port else v .answer

theorem readable (hr : Range s w table) (hs : s ≤ 2^w) (hx : x ≤ 2^w)
    {k : ℕ} (hk : k ≤ w) :
    address s w table x k ≤ s ∧ table (address s w table x k) ≤ 2^w := by
  suffices h : address s w table x k ≤ s from ⟨h,hr _ h⟩
  by_cases h : k < w
  · rw [address]
    simp only [h,ite_true]
    exact (queries hr (initial hs hx) h).2.1
  obtain rfl := hk.antisymm (Nat.le_of_not_gt h)
  obtain ⟨he,ha⟩ := run hr (initial hs hx)
  simp only [address,snapshot,input,he,lt_self_iff_false,ite_false]
  exact ha.answer

def time (w : ℕ) :=
  instructions request w + instructions advance w + instructions finish 1 + (w+1)

def space (w : ℕ) := storage request w + storage advance w + storage finish w + (w+1)

def constant := factor request + factor advance + factor finish + 1

theorem price (w : ℕ) : time w ≤ constant * (w+1) ∧ space w ≤ constant * (w+1) := by
  obtain ⟨hr,sr⟩ := costs request w w
  obtain ⟨ha,sa⟩ := costs advance w w
  obtain ⟨hf,sf⟩ := costs finish 1 w
  simp only [time,space,constant,Nat.add_mul,Nat.one_mul]
  exact ⟨Nat.add_le_add_right (Nat.add_le_add
    (Nat.add_le_add (hr.trans (Nat.mul_le_mul_left _ (Nat.le_succ _)))
      (ha.trans (Nat.mul_le_mul_left _ (Nat.le_succ _))))
    (hf.trans (Nat.mul_le_mul_left _ (by omega)))) _,
    Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add sr sa) sf) _⟩

theorem compiled (hr : Range s w table) (hs : s ≤ 2^w) (hj : j ≤ 2^w) :
    output s w table j = coordinates s w table j ∧
    (∀ k ≤ w, address s w table (j-1) k ≤ s ∧ table (address s w table (j-1) k) ≤ 2^w) ∧
    time w ≤ constant * (w+1) ∧ space w ≤ constant * (w+1) :=
  ⟨output_eq hr hs hj,fun _ hk => readable hr hs (by omega) hk,price w⟩

end CoulombDynamics.Workspace.Borrow.Lookup.ReadCursor
