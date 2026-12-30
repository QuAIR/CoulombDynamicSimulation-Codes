module

public import CoulombDynamics.Workspace.Borrow.Visible

/-!
# Restricting the active sites inside a larger prefix

The prefix can contain inactive rows. A matrix on the selected sites
acts by the identity on every other row in the prefix and outside it.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Borrow

open Matrix
open scoped Classical

variable {α I J K : Type} {n : ℕ}

def replica (s : K ↪ J) (L : Matrix (K → α) (K → α) ℂ) :
    Matrix (J → α) (J → α) ℂ :=
  Matrix.of fun y x => L (y ∘ s) (x ∘ s) *
    (if ∀ i, i ∉ Set.range s → y i = x i then 1 else 0)

theorem replica_apply (s : K ↪ J) (L : Matrix (K → α) (K → α) ℂ) (y x : J → α)
    [Decidable (∀ i, i ∉ Set.range s → y i = x i)] :
    replica s L y x = L (y ∘ s) (x ∘ s) *
      (if ∀ i, i ∉ Set.range s → y i = x i then 1 else 0) := by
  simp [replica]

theorem replica_one [DecidableEq (K → α)] [DecidableEq (J → α)] (s : K ↪ J) :
    replica s (1 : Matrix (K → α) (K → α) ℂ) = 1 := by
  ext y x
  rw [replica_apply,Matrix.one_apply,Matrix.one_apply]
  by_cases h : y = x
  · subst x
    simp
  rw [ite_eq_right h]
  by_cases ht : y ∘ s = x ∘ s
  · have hn : ¬∀ i, i ∉ Set.range s → y i = x i := by
      intro he
      apply h
      funext i
      by_cases hi : i ∈ Set.range s
      · obtain ⟨j,rfl⟩ := hi
        exact congrFun ht j
      exact he i hi
    rw [ite_eq_right hn,mul_zero]
  rw [ite_eq_right ht,zero_mul]

theorem replica_trans (s : K ↪ J) (j : J ↪ I) (L : Matrix (K → α) (K → α) ℂ) :
    replica j (replica s L) = replica (s.trans j) L := by
  ext y x
  rw [replica_apply,replica_apply,replica_apply]
  have he : (∀ i, i ∉ Set.range (s.trans j) → y i = x i) ↔
      (∀ i, i ∉ Set.range s → (y ∘ j) i = (x ∘ j) i) ∧
      ∀ i, i ∉ Set.range j → y i = x i := by
    constructor
    · intro h
      refine ⟨fun i hi => h (j i) ?_,fun i hi => h i ?_⟩
      · rintro ⟨a,ha⟩
        exact hi ⟨a,j.injective ha⟩
      rintro ⟨a,ha⟩
      exact hi ⟨s a,ha⟩
    rintro ⟨ha,hb⟩ i hi
    by_cases hj : i ∈ Set.range j
    · obtain ⟨a,rfl⟩ := hj
      exact ha a (by rintro ⟨b,rfl⟩; exact hi ⟨b,rfl⟩)
    exact hb i hj
  simp only [he]
  split_ifs <;> simp only [mul_zero,mul_one] <;> first | rfl | tauto

theorem localizes_replica (s : K ↪ J) (j : J ↪ Fin n)
    (L : Matrix (K → α) (K → α) ℂ) : Localizes j (replica s L) (replica (s.trans j) L) := by
  intro x y
  rw [← replica_trans,replica_apply]

def innerSites (t : K ↪ I) (j : J ↪ I) (h : ∀ i, t i ∈ Set.range j) : K ↪ J where
  toFun i := (h i).choose
  inj' := by
    intro i l he
    apply t.injective
    exact (h i).choose_spec.symm.trans ((congrArg j he).trans (h l).choose_spec)

theorem innerSites_trans (t : K ↪ I) (j : J ↪ I) (h : ∀ i, t i ∈ Set.range j) :
    (innerSites t j h).trans j = t :=
  Function.Embedding.ext fun i => (h i).choose_spec

end CoulombDynamics.Workspace.Borrow
