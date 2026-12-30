module

public import CoulombDynamics.Workspace.Borrow.Transfer

/-!
# A seed-dependent active subsystem in fixed physical positions

The active rows are chosen before any record values are read. The
complement of those rows can be entangled with them and with the label.
The local and global operators are direct sums over this same label.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Borrow

open Execution Matrix
open scoped Classical

variable {α β J A D X : Type} {n : ℕ}

abbrev LocalBus (J D X : Type) := (J × D) ⊕ X

def visible (J : Type) (c : α ↪ Bits D) (r : β ↪ Bits X) :
    ((J → α) × β) ↪ Bits (LocalBus J D X) where
  toFun y := Sum.elim (fun i => c (y.1 i.1) i.2) (r y.2)
  inj' := by
    intro x y h
    exact Prod.ext (funext fun i => c.injective (funext fun j => congrFun h (.inl (i,j))))
      (r.injective (funext fun j => congrFun h (.inr j)))

def visibleAt (j : J ↪ Fin n) (D X A : Type) : LocalBus J D X ↪ Wires n D (X ⊕ A) :=
  (j.prodMap (Function.Embedding.refl _)).sumMap Function.Embedding.inl

def selectRows (j : J ↪ Fin n) (ρ : β → Equiv.Perm (Fin n))
    (y : (Fin n → α) × β) : (J → α) × β :=
  (y.1 ∘ ρ y.2 ∘ j,y.2)

def Localizes (j : J ↪ Fin n) (V : Matrix (J → α) (J → α) ℂ)
    (U : Matrix (Fin n → α) (Fin n → α) ℂ) : Prop :=
  ∀ x y, U y x = V (y ∘ j) (x ∘ j) *
    (if ∀ i, i ∉ Set.range j → y i = x i then 1 else 0)

variable (j : J ↪ Fin n) (A : Type) (c : α ↪ Bits D) (r : β ↪ Bits X)
  (ρ : β → Equiv.Perm (Fin n))

theorem visible_rest (z : β) (x y : Fin n → α) :
    rest (visibleAt j D X A) (seeded A c r ρ (y,z)) =
      rest (visibleAt j D X A) (seeded A c r ρ (x,z)) ↔
    ∀ i, i ∉ Set.range (j.trans (ρ z).toEmbedding) → y i = x i := by
  rw [rest_eq_iff]
  constructor
  · intro h i hi
    obtain ⟨i,rfl⟩ := (ρ z).surjective i
    apply c.injective
    funext b
    have ho : Sum.inl (i,b) ∉ Set.range (visibleAt j D X A) := by
      rintro ⟨⟨k,d⟩|d,hk⟩
      · have hj : j k = i := congrArg Prod.fst (Sum.inl.inj hk)
        exact hi ⟨k,congrArg (ρ z) hj⟩
      cases hk
    exact h _ ho
  rintro h (⟨i,b⟩|b) hb
  · have ho : ρ z i ∉ Set.range (j.trans (ρ z).toEmbedding) := by
      rintro ⟨k,hk⟩
      have hj : j k = i := (ρ z).injective hk
      subst i
      exact hb ⟨.inl (k,b),rfl⟩
    exact congrArg (fun v => c v b) (h _ ho)
  rfl

theorem visible_rebuild (z : β) (x : Fin n → α) (v : J → α) :
    ∃ y : (Fin n → α) × β, selectRows j ρ y = (v,z) ∧
      rest (visibleAt j D X A) (seeded A c r ρ y) =
        rest (visibleAt j D X A) (seeded A c r ρ (x,z)) := by
  let f := j.trans (ρ z).toEmbedding
  refine ⟨(Function.extend f v x,z),Prod.ext (funext fun i => f.injective.extend_apply v x i) rfl,?_⟩
  rw [visible_rest]
  exact fun i hi => Function.extend_apply' _ _ _ hi

theorem visible_restriction [DecidableEq β] [Fintype J] [Fintype D] [DecidableEq D]
    [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A]
    {V : β → Matrix (J → α) (J → α) ℂ}
    {U : β → Matrix (Fin n → α) (Fin n → α) ℂ}
    (h : ∀ z, Localizes (j.trans (ρ z).toEmbedding) (V z) (U z)) :
    Restriction (visibleAt j D X A) (seeded A c r ρ) (visible J c r)
      (selectRows j ρ) (blockDiagonal V) (blockDiagonal U) where
  view x := by funext b; rcases b with ⟨i,d⟩|b <;> rfl
  entries := by
    rintro ⟨x,z⟩ ⟨y,t⟩
    by_cases he : t = z
    · subst t
      simp only [blockDiagonal_apply,selectRows,ite_true,h z x y,visible_rest]
      split_ifs <;> rfl
    simp [blockDiagonal_apply,selectRows,he]
  closed := by
    rintro ⟨x,z⟩ ⟨v,t⟩ hv
    have he : t = z := by
      by_contra hn
      simp [blockDiagonal_apply,selectRows,hn] at hv
    subst t
    exact visible_rebuild j A c r ρ z x v

end CoulombDynamics.Workspace.Borrow
