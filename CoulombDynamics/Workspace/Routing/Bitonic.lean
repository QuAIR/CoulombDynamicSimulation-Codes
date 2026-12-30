module

public import CoulombDynamics.Workspace.Routing.Cyclic

/-!
# Batcher's bitonic sorting network

On 2^(k+1) rows the network uses (k+1)(k+2)/2 layers, each with exactly
2^k disjoint comparison switches. The orientation of each switch is
fixed before the input is known.
-/

@[expose] public section
noncomputable section

namespace CoulombDynamics.Workspace.Routing

variable {k : ℕ} {x : Rows (k+1) ℕ}

def Before (up : Bool) (a b : ℕ) : Prop := if up then a ≤ b else b ≤ a

def Sorted (up : Bool) (x : Rows k ℕ) : Prop :=
  ∀ ⦃i j⦄, i ≤ j → Before up (x i) (x j)

theorem sorted_halves (up : Bool) (hf : Sorted up (x ∘ front)) (hb : Sorted up (x ∘ back))
    (hc : ∀ i j, Before up (x (front i)) (x (back j))) : Sorted up x := by
  intro i j
  induction i using half_cases <;> induction j using half_cases
  · exact fun h => hf h
  · exact fun _ => hc _ _
  · intro h
    simp only [Fin.le_def, val_front, val_back] at h
    omega
  intro h
  simp only [Fin.le_def, val_back, Nat.add_le_add_iff_left] at h
  exact hb h

def first (k : ℕ) (up : Bool) : Layer k :=
  if up then halves k else (Equiv.sumComm _ _).trans (halves k)

theorem sift_ascending (x : Rows (k+1) ℕ) :
    sift (first k true) x ∘ front = lows x ∧ sift (first k true) x ∘ back = highs x := by
  constructor <;> funext i <;> simp [front, back, first, lows, highs]

theorem sift_descending (x : Rows (k+1) ℕ) :
    sift (first k false) x ∘ front = highs x ∧ sift (first k false) x ∘ back = lows x := by
  let e := first k false
  have hl (i : Index k) : e (.inl i) = back i := rfl
  have hr (i : Index k) : e (.inr i) = front i := rfl
  constructor
  · funext i
    simpa only [hl,hr,Function.comp_apply,highs,max_comm] using sift_second e x i
  funext i
  simpa only [hl,hr,Function.comp_apply,lows,min_comm] using sift_first e x i

theorem sorted_one (up : Bool) (x : Rows 0 ℕ) : Sorted up x := by
  intro i j _
  have he : i = j := by apply Fin.ext; have := i.isLt; have := j.isLt; simp_all
  simp [he, Before]

def merge : (k : ℕ) → Bool → List (Layer k)
  | 0, up => [first 0 up]
  | k+1, up => first (k+1) up :: (merge k up).zipWith stack (merge k up)

@[simp] theorem merge_length (k : ℕ) (up : Bool) : (merge k up).length = k+1 := by
  induction k <;> simp_all [merge]

theorem merge_correct (up : Bool) (hx : Cyclic x) : Sorted up (pass (merge k up) x) := by
  induction k with
  | zero =>
    rw [merge,pass_cons,pass_nil]
    refine sorted_halves up (sorted_one _ _) (sorted_one _ _) ?_
    intro i j
    cases up
    · have h := sift_descending x
      exact (show (sift (first 0 false) x ∘ back) j ≤ (sift (first 0 false) x ∘ front) i by
        rw [h.1,h.2]; exact hx.separated j i)
    have h := sift_ascending x
    exact (show (sift (first 0 true) x ∘ front) i ≤ (sift (first 0 true) x ∘ back) j by
      rw [h.1,h.2]; exact hx.separated i j)
  | succ k ih =>
    rw [merge,pass_cons]
    have hh := pass_stack (merge k up) (merge k up) rfl (sift (first (k+1) up) x)
    cases up
    · rw [(sift_descending x).1,(sift_descending x).2] at hh
      refine sorted_halves false (hh.1.symm ▸ ih hx.upper) (hh.2.symm ▸ ih hx.lower) ?_
      intro i j
      change (_ ∘ back) j ≤ (_ ∘ front) i
      erw [hh.1,hh.2]
      obtain ⟨a,ha⟩ := pass_image (merge k false) (highs x) i
      obtain ⟨b,hb⟩ := pass_image (merge k false) (lows x) j
      rw [ha,hb]
      exact hx.separated b a
    rw [(sift_ascending x).1,(sift_ascending x).2] at hh
    refine sorted_halves true (hh.1.symm ▸ ih hx.lower) (hh.2.symm ▸ ih hx.upper) ?_
    intro i j
    change (_ ∘ front) i ≤ (_ ∘ back) j
    erw [hh.1,hh.2]
    obtain ⟨a,ha⟩ := pass_image (merge k true) (lows x) i
    obtain ⟨b,hb⟩ := pass_image (merge k true) (highs x) j
    rw [ha,hb]
    exact hx.separated a b

def sort : (k : ℕ) → Bool → List (Layer k)
  | 0, up => merge 0 up
  | k+1, up => (sort k true).zipWith stack (sort k false) ++ merge (k+1) up

theorem sort_layers (k : ℕ) (up : Bool) :
    2*(sort k up).length = (k+1)*(k+2) := by
  induction k generalizing up with
  | zero => simp [sort]
  | succ k ih =>
    have he : (sort k true).length = (sort k false).length := by
      have := ih true; have := ih false; omega
    rw [sort, List.length_append, List.length_zipWith, he, min_self, merge_length, mul_add, ih]
    ring

theorem sort_correct (up : Bool) (x : Rows (k+1) ℕ) : Sorted up (pass (sort k up) x) := by
  induction k generalizing up with
  | zero =>
    exact merge_correct up (cyclic_join (sorted_one true _) (sorted_one false _))
  | succ k ih =>
    have he : (sort k true).length = (sort k false).length := by
      have := sort_layers k true; have := sort_layers k false; omega
    rw [sort,pass_append]
    have hh := pass_stack _ _ he x
    refine merge_correct up (cyclic_join ?_ ?_)
    · rw [hh.1]
      exact ih true _
    rw [hh.2]
    exact ih false _

end CoulombDynamics.Workspace.Routing
