module

public import CoulombDynamics.Partition.ScatterCost

/-!
# Partial transfers between two arbitrary finite arrays

Source words contain the one-based destination address or zero. Every
destination is tagged with a fixed odd key. The two-sort construction
then pairs the addressed rows and fixes all other rows.
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.Transit

open Execution Workspace Workspace.Routing Exchange
open scoped Classical

variable {S T I U : Type} {k w : ℕ}

structure Match (addr : T → ℕ) (x : S → ℕ)
    (p u : S → Bits I) (q v : T → Bits I) : Prop where
  source : ∀ s, (x s = 0 ∧ u s = p s) ∨
    ∃ t, x s = addr t + 1 ∧ u s = q t ∧ v t = p s
  unique : ∀ s r, x s = x r → x s ≠ 0 → s = r
  target : ∀ t, (∀ s, x s ≠ addr t + 1) → v t = q t

variable {addr : T → ℕ} {x : S → ℕ} {p u : S → Bits I} {q v : T → Bits I}

/-- Prove a transfer by listing its links and the two complements. -/
theorem match_links (src : U ↪ S) (dst : U ↪ T) (ha : Function.Injective addr)
    (hs : ∀ i, x (src i) = addr (dst i) + 1 ∧
      u (src i) = q (dst i) ∧ v (dst i) = p (src i))
    (hp : ∀ s, s ∉ Set.range src → x s = 0 ∧ u s = p s)
    (hq : ∀ t, t ∉ Set.range dst → v t = q t) :
    Match addr x p u q v := by
  constructor
  · intro s
    by_cases h : s ∈ Set.range src
    · obtain ⟨i,rfl⟩ := h
      exact .inr ⟨_,hs i⟩
    exact .inl (hp s h)
  · intro s r h hr
    have hn : x r ≠ 0 := h ▸ hr
    obtain ⟨i,rfl⟩ : s ∈ Set.range src := Classical.byContradiction (fun h => hr (hp s h).1)
    obtain ⟨j,rfl⟩ : r ∈ Set.range src := Classical.byContradiction (fun h => hn (hp r h).1)
    rw [(hs i).1,(hs j).1] at h
    exact congrArg src (dst.injective (ha (Nat.succ.inj h)))
  · intro t h
    apply hq t
    rintro ⟨i,rfl⟩
    exact h (src i) (hs i).1

variable (e : (S ⊕ T) ↪ Index (k+1))

def expand {A : Type} [Zero A] (a : S → A) (b : T → A) (i : Index (k+1)) : A :=
  if h : ∃ j, e j = i then Sum.elim a b h.choose else 0

@[simp] theorem expand_on {A : Type} [Zero A] (a : S → A) (b : T → A) (j : S ⊕ T) :
    expand e a b (e j) = Sum.elim a b j := by
  have he : ∃ z, e z = e j := ⟨j,rfl⟩
  rw [expand,dite_eq_left he,e.injective he.choose_spec]

theorem expand_off {A : Type} [Zero A] (a : S → A) (b : T → A)
    {i : Index (k+1)} (hi : i ∉ Set.range e) : expand e a b i = 0 :=
  dite_eq_right hi

theorem cases_cell (i : Index (k+1)) :
    i ∉ Set.range e ∨ (∃ s, i = e (.inl s)) ∨ (∃ t, i = e (.inr t)) := by
  by_cases h : i ∈ Set.range e
  · obtain ⟨s|t,rfl⟩ := h
    · exact .inr (.inl ⟨_,rfl⟩)
    · exact .inr (.inr ⟨_,rfl⟩)
  exact .inl h

def tags (addr : T → ℕ) (x : S → ℕ) :=
  expand e (fun s => 2*x s) (fun t => 2*(addr t+1)+1)

@[simp] theorem source_tag (s : S) : tags e addr x (e (.inl s)) = 2*x s := by
  rw [tags,expand_on]; rfl

@[simp] theorem target_tag (t : T) : tags e addr x (e (.inr t)) = 2*(addr t+1)+1 := by
  rw [tags,expand_on]; rfl

theorem tags_lt (h : Match addr x p u q v) (hw : ∀ t, addr t + 1 < 2^w)
    (i : Index (k+1)) : tags e addr x i < 2^(w+1) := by
  rw [pow_succ]
  rcases cases_cell e i with hi|⟨s,rfl⟩|⟨t,rfl⟩
  · rw [tags,expand_off _ _ _ hi]; positivity
  · rw [source_tag]
    rcases h.source s with ⟨hz,_⟩|⟨t,ht,_⟩
    · rw [hz,mul_zero]; positivity
    · have := hw t; omega
  rw [target_tag]
  have := hw t
  omega

theorem fix_zero {i : Index (k+1)} (hi : tags e addr x i = 0) :
    perm (tags e addr x) i = i := by
  refine perm_unmatched fun j => ?_
  rw [hi,show Exchange.toggle 0 = 1 by decide]
  rcases cases_cell e j with hj|⟨s,rfl⟩|⟨t,rfl⟩
  · rw [tags,expand_off _ _ _ hj]; decide
  · rw [source_tag]; omega
  rw [target_tag]; omega

theorem pair (ha : Function.Injective addr) (h : Match addr x p u q v) {s : S} {t : T}
    (ht : x s = addr t + 1) :
    perm (tags e addr x) (e (.inl s)) = e (.inr t) ∧
      perm (tags e addr x) (e (.inr t)) = e (.inl s) := by
  have he : tags e addr x (e (.inr t)) = Exchange.toggle (tags e addr x (e (.inl s))) := by
    rw [target_tag,source_tag,ht,toggle_even]
  have hs (i : Index (k+1)) (hi : tags e addr x i = tags e addr x (e (.inl s))) :
      i = e (.inl s) := by
    rw [source_tag] at hi
    rcases cases_cell e i with hj|⟨r,rfl⟩|⟨r,rfl⟩
    · rw [tags,expand_off _ _ _ hj] at hi; omega
    · rw [source_tag] at hi
      rw [h.unique r s (by omega) (by omega)]
    rw [target_tag] at hi; omega
  have hu (i : Index (k+1)) (hi : tags e addr x i = tags e addr x (e (.inr t))) :
      i = e (.inr t) := by
    rw [target_tag] at hi
    rcases cases_cell e i with hj|⟨r,rfl⟩|⟨r,rfl⟩
    · rw [tags,expand_off _ _ _ hj] at hi; omega
    · rw [source_tag] at hi; omega
    rw [target_tag] at hi
    rw [ha (show addr r = addr t by omega)]
  exact ⟨perm_pair he hs hu,perm_pair_rev he hs hu⟩

theorem route (ha : Function.Injective addr) (h : Match addr x p u q v) :
    expand e p q ∘ perm (tags e addr x) = expand e u v := by
  funext i
  rw [Function.comp_apply]
  rcases cases_cell e i with hi|⟨s,rfl⟩|⟨t,rfl⟩
  · rw [fix_zero e (expand_off _ _ _ hi),expand_off _ _ _ hi,expand_off _ _ _ hi]
  · rcases h.source s with ⟨hz,hm⟩|⟨t,ht,hm,_⟩
    · rw [fix_zero e (by rw [source_tag,hz,mul_zero]),expand_on,expand_on]
      exact hm.symm
    rw [(pair e ha h ht).1,expand_on,expand_on]
    exact hm.symm
  · by_cases ht : ∃ s, x s = addr t + 1
    · obtain ⟨s,hs⟩ := ht
      rw [(pair e ha h hs).2,expand_on,expand_on]
      rcases h.source s with ⟨hz,_⟩|⟨t',ht',_,hm⟩
      · omega
      rw [show t = t' from ha (by omega)]
      exact hm.symm
    push Not at ht
    have hf : perm (tags e addr x) (e (.inr t)) = e (.inr t) := by
      refine perm_unmatched fun j => ?_
      rw [target_tag,toggle_odd]
      rcases cases_cell e j with hj|⟨s,rfl⟩|⟨s,rfl⟩
      · rw [tags,expand_off _ _ _ hj]; omega
      · rw [source_tag]; have := ht s; omega
      rw [target_tag]; omega
    rw [hf,expand_on,expand_on]
    exact (h.target t ht).symm

end CoulombDynamics.Partition.Transit
