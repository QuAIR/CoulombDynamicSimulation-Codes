module

public import CoulombDynamics.Uniform.Stream.Bounds

/-!
# Pointwise transformations preserve the stream shape
-/

@[expose] public section
namespace CoulombDynamics.Uniform.Stream

variable {α β : Type} {b d v m : ℕ} {s : Stream α}

@[simp] theorem visits_reverse (s : Stream α) : s.reverse.visits = s.visits := by
  induction s with
  | leaf => rfl
  | append _ _ hs ht => rw [reverse,visits,visits,hs,ht]; omega
  | loop n f ih =>
    rw [reverse,visits,visits]
    simp only [ih]
    exact congrArg (·+1) (Equiv.sum_comp (Fin.revPerm : Equiv.Perm (Fin n))
      (fun i => (f i).visits))

@[simp] theorem visits_map (g : α → β) (s : Stream α) : (s.map g).visits = s.visits := by
  induction s <;> simp_all [map,visits]

@[simp] theorem visits_expand (g : α → List β) (s : Stream α) :
    (s.expand g).visits = s.visits := by
  induction s <;> simp_all [expand,visits]

theorem Fits.reverse (h : s.Fits b d) : s.reverse.Fits b d := by
  induction s generalizing d with
  | leaf p => simpa [Stream.reverse,Fits] using h
  | append _ _ hs ht =>
    rw [Fits] at h
    rw [Stream.reverse,Fits]
    exact ⟨h.1,ht h.2.2,hs h.2.1⟩
  | loop n f ih =>
    rw [Fits] at h
    rw [Stream.reverse,Fits]
    exact ⟨h.1,fun i => ih i.rev (h.2 _)⟩

theorem Fits.map (h : s.Fits b d) (g : α → β) : (s.map g).Fits b d := by
  induction s generalizing d with
  | leaf p => simpa [Stream.map,Fits] using h
  | append _ _ hs ht =>
    rw [Fits] at h
    rw [Stream.map,Fits]
    exact ⟨h.1,hs h.2.1,ht h.2.2⟩
  | loop n f ih =>
    rw [Fits] at h
    rw [Stream.map,Fits]
    exact ⟨h.1,fun i => ih i (h.2 _)⟩

theorem Fits.expand (h : s.Fits b d) (g : α → List β) (hg : ∀ x, (g x).length ≤ m) :
    (s.expand g).Fits (b*m) d := by
  induction s generalizing d with
  | leaf p =>
    rw [Fits] at h
    rw [Stream.expand,Fits]
    refine le_trans ?_ (Nat.mul_le_mul_right _ h)
    clear h
    induction p with
    | nil => simp
    | cons x p ih =>
      rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm]
      exact Nat.add_le_add ih (hg x)
  | append _ _ hs ht =>
    rw [Fits] at h
    rw [Stream.expand,Fits]
    exact ⟨h.1,hs h.2.1,ht h.2.2⟩
  | loop n f ih =>
    rw [Fits] at h
    rw [Stream.expand,Fits]
    exact ⟨h.1,fun i => ih i (h.2 _)⟩

theorem Bound.reverse (h : s.Bound b d v) : s.reverse.Bound b d v :=
  ⟨h.fits.reverse,by rw [visits_reverse]; exact h.nodes⟩

theorem Bound.map (h : s.Bound b d v) (g : α → β) : (s.map g).Bound b d v :=
  ⟨h.fits.map g,by rw [visits_map]; exact h.nodes⟩

theorem Bound.expand (h : s.Bound b d v) (g : α → List β) (hg : ∀ x, (g x).length ≤ m) :
    (s.expand g).Bound (b*m) d v :=
  ⟨h.fits.expand g hg,by rw [visits_expand]; exact h.nodes⟩

end CoulombDynamics.Uniform.Stream
