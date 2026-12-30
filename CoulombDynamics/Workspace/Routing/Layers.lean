module

public import CoulombDynamics.Workspace.Binary

/-!
# Disjoint layers of dyadic comparison networks

A layer pairs every row exactly once. Its orientation is the order of
the two wires in each pair. Serial composition is list concatenation.
Parallel composition combines two layers by an explicit equivalence.
-/

@[expose] public section
noncomputable section

namespace CoulombDynamics.Workspace.Routing

abbrev Index (k : ℕ) := Fin (2^k)

abbrev Rows (k : ℕ) (A : Type*) := Index k → A

abbrev Layer (k : ℕ) := (Index k ⊕ Index k) ≃ Index (k+1)

variable {k : ℕ} {A : Type*}

def halves (k : ℕ) : Layer k :=
  finSumFinEquiv.trans (finCongr (show 2^k+2^k=2^(k+1) by rw [pow_succ, mul_two]))

def front (i : Index k) := halves k (.inl i)
def back (i : Index k) := halves k (.inr i)

@[simp] theorem val_front (i : Index k) : (front i).val = i.val := rfl
@[simp] theorem val_back (i : Index k) : (back i).val = 2^k+i.val := rfl

theorem half_cases {C : Index (k+1) → Prop} (h₀ : ∀ i, C (front i)) (h₁ : ∀ i, C (back i))
    (j : Index (k+1)) : C j := by
  obtain ⟨i|i,rfl⟩ := (halves k).surjective j
  · exact h₀ i
  exact h₁ i

def pack (e : Layer k) (x y : Rows k A) : Rows (k+1) A := Sum.elim x y ∘ e.symm

@[simp] theorem pack_first (e : Layer k) (x y : Rows k A) (i : Index k) :
    pack e x y (e (.inl i)) = x i := by simp [pack]

@[simp] theorem pack_second (e : Layer k) (x y : Rows k A) (i : Index k) :
    pack e x y (e (.inr i)) = y i := by simp [pack]

def sift (e : Layer k) (x : Rows (k+1) ℕ) : Rows (k+1) ℕ :=
  pack e (fun i => min (x (e (.inl i))) (x (e (.inr i))))
    (fun i => max (x (e (.inl i))) (x (e (.inr i))))

@[simp] theorem sift_first (e : Layer k) (x : Rows (k+1) ℕ) (i : Index k) :
    sift e x (e (.inl i)) = min (x (e (.inl i))) (x (e (.inr i))) := pack_first _ _ _ _

@[simp] theorem sift_second (e : Layer k) (x : Rows (k+1) ℕ) (i : Index k) :
    sift e x (e (.inr i)) = max (x (e (.inl i))) (x (e (.inr i))) := pack_second _ _ _ _

def pass (l : List (Layer k)) (x : Rows (k+1) ℕ) := l.foldl (fun x e => sift e x) x

@[simp] theorem pass_nil (x : Rows (k+1) ℕ) : pass [] x = x := rfl

theorem pass_cons (e : Layer k) (l : List (Layer k)) (x : Rows (k+1) ℕ) :
    pass (e :: l) x = pass l (sift e x) := rfl

theorem pass_append (l r : List (Layer k)) (x : Rows (k+1) ℕ) :
    pass (l++r) x = pass r (pass l x) := List.foldl_append

def stack (e f : Layer k) : Layer (k+1) :=
  ((Equiv.sumCongr (halves k).symm (halves k).symm).trans
    (Equiv.sumSumSumComm _ _ _ _)).trans
    ((Equiv.sumCongr e f).trans (halves (k+1)))

@[simp] theorem stack_lf (e f : Layer k) (i : Index k) :
    stack e f (.inl (front i)) = front (e (.inl i)) := by
  simp [stack,front,Equiv.sumSumSumComm]

@[simp] theorem stack_rf (e f : Layer k) (i : Index k) :
    stack e f (.inr (front i)) = front (e (.inr i)) := by
  simp [stack,front,Equiv.sumSumSumComm]

@[simp] theorem stack_lb (e f : Layer k) (i : Index k) :
    stack e f (.inl (back i)) = back (f (.inl i)) := by
  simp [stack,back,Equiv.sumSumSumComm]

@[simp] theorem stack_rb (e f : Layer k) (i : Index k) :
    stack e f (.inr (back i)) = back (f (.inr i)) := by
  simp [stack,back,Equiv.sumSumSumComm]

theorem sift_front (e f : Layer k) (x : Rows (k+2) ℕ) :
    sift (stack e f) x ∘ front = sift e (x ∘ front) := by
  funext j
  obtain ⟨i|i,rfl⟩ := e.surjective j
  · simpa using sift_first (stack e f) x (front i)
  simpa using sift_second (stack e f) x (front i)

theorem sift_back (e f : Layer k) (x : Rows (k+2) ℕ) :
    sift (stack e f) x ∘ back = sift f (x ∘ back) := by
  funext j
  obtain ⟨i|i,rfl⟩ := f.surjective j
  · simpa using sift_first (stack e f) x (back i)
  simpa using sift_second (stack e f) x (back i)

theorem pass_stack (l r : List (Layer k)) (h : l.length = r.length) (x : Rows (k+2) ℕ) :
    pass (l.zipWith stack r) x ∘ front = pass l (x ∘ front) ∧
    pass (l.zipWith stack r) x ∘ back = pass r (x ∘ back) := by
  induction l generalizing r x with
  | nil => cases r <;> simp_all
  | cons e l ih =>
    cases r with
    | nil => simp at h
    | cons f r =>
      have h₁ := ih r (by simpa using h) (sift (stack e f) x)
      rw [sift_front, sift_back] at h₁
      exact h₁

theorem pass_image (l : List (Layer k)) (x : Rows (k+1) ℕ) (i : Index (k+1)) :
    ∃ j, pass l x i = x j := by
  induction l generalizing x with
  | nil => exact ⟨_,rfl⟩
  | cons e l ih =>
    obtain ⟨j,hj⟩ := ih (sift e x)
    rw [pass_cons,hj]
    obtain ⟨j|j,rfl⟩ := e.surjective j
    · rw [sift_first]
      rcases le_total (x (e (.inl j))) (x (e (.inr j))) with h|h
      · exact ⟨_,min_eq_left h⟩
      exact ⟨_,min_eq_right h⟩
    rw [sift_second]
    rcases le_total (x (e (.inl j))) (x (e (.inr j))) with h|h
    · exact ⟨_,max_eq_right h⟩
    exact ⟨_,max_eq_left h⟩

end CoulombDynamics.Workspace.Routing
