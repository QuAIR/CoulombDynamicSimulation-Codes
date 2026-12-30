module

public import CoulombDynamics.Workspace.Borrow.Invoke
public import CoulombDynamics.Workspace.Borrow.Records

/-!
# Exchange promise in a superposition of arrangements

The routing permutation only depends on a classical label. This label
can itself be in a superposition and entangled with all record values.
The odd-exchange promise survives arbitrary whole-pair permutations.
-/

@[expose] public section
noncomputable section

namespace CoulombDynamics.Workspace.Borrow

open Execution Matrix Function.Embedding

variable {α β D A X : Type} {n k h a : ℕ}

def seeded (A : Type) (c : α ↪ Bits D) (r : β ↪ Bits X) (ρ : β → Equiv.Perm (Fin n)) :
    ((Fin n → α) × β) ↪ Bits (Wires n D (X ⊕ A)) where
  toFun y := Sum.elim (records n c (y.1 ∘ ρ y.2)) (Sum.elim (r y.2) 0)
  inj' := by
    rintro ⟨x,b⟩ ⟨y,d⟩ he
    have hb : b = d := r.injective (funext fun i => congrFun he (.inr (.inl i)))
    subst d
    have hxy : x ∘ ρ b = y ∘ ρ b :=
      (records n c).injective (funext fun i => congrFun he (.inl i))
    exact Prod.ext ((ρ b).surjective.injective_comp_right hxy) rfl

variable (p : Fin k × Bool ↪ Fin n)

def subpairs (l : Fin h ↪ Fin k) : Fin h × Bool ↪ Fin n :=
  (l.prodMap (Function.Embedding.refl Bool)).trans p

def liftPairs (u : Equiv.Perm (Fin k)) : Equiv.Perm (Fin n) :=
  Equiv.Perm.viaFintypeEmbedding (Equiv.prodCongr u (Equiv.refl Bool)) p

@[simp] theorem liftPairs_at (u : Equiv.Perm (Fin k)) (i : Fin k) (b : Bool) :
    liftPairs p u (p (i,b)) = p (u i,b) :=
  Equiv.Perm.viaFintypeEmbedding_apply_image _ _ _

theorem liftPairs_off (u : Equiv.Perm (Fin k)) {i : Fin n} (hi : i ∉ Set.range p) :
    liftPairs p u i = i :=
  Equiv.Perm.viaFintypeEmbedding_apply_notMem_range _ _ hi

def SeedPaired (ψ : ((Fin n → α) × β) → ℂ) : Prop :=
  ∀ z : β, Paired p (fun x => ψ (x,z))

variable (e : Fin a ≃ D) (A : Type) (c : α ↪ Bits D) (r : β ↪ Bits X)
  (ρ : β → Equiv.Perm (Fin n))

theorem exchange_seeded (i : Fin k) (x : Fin n → α) (z : β) :
    exchangeAt (sites p e (X ⊕ A) i) (seeded A c r ρ (x,z)) =
      seeded A c r ρ (x ∘ Equiv.swap (ρ z (p (i,false))) (ρ z (p (i,true))),z) := by
  let f := sites p e (X ⊕ A) i
  funext j
  rcases j with ⟨j,b⟩|j
  · obtain ⟨u,rfl⟩ := e.surjective b
    change _ = c (x (Equiv.swap (ρ z (p (i,false))) (ρ z (p (i,true))) (ρ z j))) (e u)
    rw [(ρ z).injective.swap_apply]
    by_cases h₁ : j = p (i,false)
    · subst j
      change exchangeAt f _ (f (.inl u)) = _
      rw [exchangeAt,overwrite_inside,Equiv.swap_apply_left]
      rfl
    by_cases h₂ : j = p (i,true)
    · subst j
      change exchangeAt f _ (f (.inr u)) = _
      rw [exchangeAt,overwrite_inside,Equiv.swap_apply_right]
      rfl
    have hn : Sum.inl (j,e u) ∉ Set.range f := by
      rintro ⟨a|a,ha⟩ <;> simp [f,sites,Ne.symm h₁,Ne.symm h₂] at ha
    rw [exchangeAt,overwrite_outside _ _ _ hn,Equiv.swap_apply_of_ne_of_ne h₁ h₂]
    rfl
  have hn : Sum.inr j ∉ Set.range f := by rintro ⟨a|a,ha⟩ <;> cases ha
  rw [exchangeAt,overwrite_outside _ _ _ hn]
  rfl

theorem exchange_lifted (l : Fin h ↪ Fin k) (u : β → Equiv.Perm (Fin k))
    (i : Fin h) (x : Fin n → α) (z : β) :
    exchangeAt (sites (subpairs p l) e (X ⊕ A) i)
      (seeded A c r (liftPairs p ∘ u) (x,z)) =
    seeded A c r (liftPairs p ∘ u)
      (x ∘ Equiv.swap (p (u z (l i),false)) (p (u z (l i),true)),z) := by
  rw [exchange_seeded]
  simp only [Function.comp_apply,show ∀ b, subpairs p l (i,b) = p (l i,b) from fun b => rfl,
    liftPairs_at]

variable [Fintype α] [Fintype β] [Fintype D] [Fintype X] [Fintype A]

theorem negative_lifted [DecidableEq D] [DecidableEq X] [DecidableEq A]
    (l : Fin h ↪ Fin k) (u : β → Equiv.Perm (Fin k))
    {ψ : ((Fin n → α) × β) → ℂ} (i : Fin h)
    (hp : ∀ z x, ψ (x ∘ Equiv.swap (p (u z (l i),false)) (p (u z (l i),true)),z) = -ψ (x,z)) :
    Negative (sites (subpairs p l) e (X ⊕ A) i)
      (encode (seeded A c r (liftPairs p ∘ u)) *ᵥ ψ) := by
  intro y
  by_cases hy : y ∈ Set.range (seeded A c r (liftPairs p ∘ u))
  · obtain ⟨⟨x,z⟩,rfl⟩ := hy
    rw [exchange_lifted,encode_on,encode_on]
    exact hp z x
  have hn : exchangeAt (sites (subpairs p l) e (X ⊕ A) i) y ∉
      Set.range (seeded A c r (liftPairs p ∘ u)) := by
    rintro ⟨⟨x,z⟩,hx⟩
    apply hy
    refine ⟨(x ∘ Equiv.swap (p (u z (l i),false)) (p (u z (l i),true)),z),?_⟩
    rw [← exchange_lifted p e A c r l u i x z,hx]
    exact exchangeAt_twice _ y
  rw [encode_off _ _ hn,encode_off _ _ hy,neg_zero]

theorem scratch_seeded (s : Fin (a+1) ↪ A) (ψ : ((Fin n → α) × β) → ℂ) :
    ZeroOn (recordsBank p e (s.trans (inr (α:=X)))).scratch
      (encode (seeded A c r ρ) *ᵥ ψ) := by
  intro i x hx
  apply encode_off
  rintro ⟨y,rfl⟩
  exact hx rfl

end CoulombDynamics.Workspace.Borrow
