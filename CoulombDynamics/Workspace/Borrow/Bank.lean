module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Workspace.Borrow.Donor

/-!
# A bank of disjoint donors

Consecutive extractions share one scratch register. Each subsequent
operation leaves all previous output bits untouched. The number of
additional work wires does not grow with the number of pairs.
-/

@[expose] public section
noncomputable section

namespace CoulombDynamics.Workspace.Borrow

open Execution Matrix

variable {w : ℕ} {U I W : Type}

structure Bank (I W : Type) (w : ℕ) where
  donor : I → Pair w ↪ W
  scratch : Fin (w+1) ↪ W
  separate : ∀ i j, i ≠ j → Apart (donor i) (donor j)
  disjoint : ∀ i, Apart (donor i) scratch

section Locality

variable [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]

theorem Negative.preserved {e : Pair w ↪ W} {f : U ↪ W} {ψ : Bits W → ℂ}
    (h : Negative e ψ) (hf : Apart e f) (p : Code U) :
    Negative e (Code.eval (Code.onWires f p) *ᵥ ψ) := by
  intro x
  have he : exchangeAt e x ∘ f = x ∘ f := hf.comp _ _
  have ha (z : Bits U) :
      overwrite f z (exchangeAt e x) = exchangeAt e (overwrite f z x) := by
    have h₁ : overwrite f z x ∘ e ∘ Sum.swap = x ∘ e ∘ Sum.swap :=
      congrArg (fun a : Bits (Pair w) => a ∘ Sum.swap) (hf.symm.comp z x)
    rw [exchangeAt, exchangeAt, h₁, hf.swap]
  rw [Code.eval_onWires, place_mulVec, place_mulVec, he, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun z _ => by rw [ha, h, mul_neg]

theorem ZeroAt.preserved {j : W} {f : U ↪ W} {ψ : Bits W → ℂ}
    (h : ZeroAt j ψ) (hf : j ∉ Set.range f) (p : Code U) :
    ZeroAt j (Code.eval (Code.onWires f p) *ᵥ ψ) := by
  intro x hx
  rw [Code.eval_onWires, place_mulVec]
  exact Finset.sum_eq_zero fun z _ => mul_eq_zero_of_right _
    (h _ (by rw [overwrite_outside _ _ _ hf]; exact hx))

end Locality

namespace Bank

variable (B : Bank I W w)

def outputs (t : Fin w) : I ↪ W where
  toFun i := B.donor i (.inl t)
  inj' := fun i j h => by
    by_contra hij
    exact B.separate i j hij _ _ h

theorem outputs_scratch (t : Fin w) : Apart (B.outputs t) B.scratch :=
  fun i j => B.disjoint i _ j

theorem apart_attach {i j : I} (h : i ≠ j) :
    Apart (B.donor i) (attach _ _ (B.disjoint j)) := by
  rintro u (v|v|v)
  · exact B.separate i j h _ _
  · exact B.separate i j h _ _
  exact B.disjoint i _ _

def loan (t : Fin w) (l : List I) : Code W := l.flatMap fun i => borrow t (B.disjoint i)

def collect [Fintype I] [Address I] (t : Fin w) : Code W := B.loan t (Address.entries _)

theorem collect_cost [Fintype I] [Address I] (t : Fin w) :
    (B.collect t).length ≤ Fintype.card I * (125*w^2 + 86*w + 4) := by
  have h := flatMap_cost (fun i => borrow t (B.disjoint i))
    (fun _ => borrow_cost _ _) (Address.entries _)
  simpa [collect, loan] using h

variable [Fintype W] [DecidableEq W]

theorem loan_preserves (t : Fin w) {l : List I} {i : I} (h : i ∉ l)
    {ψ : Bits W → ℂ} (hz : ZeroAt (B.outputs t i) ψ) :
    ZeroAt (B.outputs t i) (Code.eval (B.loan t l) *ᵥ ψ) := by
  induction l generalizing ψ with
  | nil => simpa [loan] using hz
  | cons j l ih =>
    rw [List.mem_cons, not_or] at h
    obtain ⟨hij,hl⟩ := h
    have h₁ : B.outputs t i ∉ Set.range (attach _ _ (B.disjoint j)) :=
      fun ⟨a,ha⟩ => B.apart_attach hij (.inl t) a ha.symm
    rw [loan, List.flatMap_cons, Code.eval_append, ← mulVec_mulVec]
    exact ih hl (hz.preserved h₁ _)

theorem loan_clean (t : Fin w) {l : List I} (hl : l.Nodup)
    {ψ : Bits W → ℂ} (h : ∀ i ∈ l, Negative (B.donor i) ψ) (hs : ZeroOn B.scratch ψ) :
    (∀ i ∈ l, ZeroAt (B.outputs t i) (Code.eval (B.loan t l) *ᵥ ψ)) ∧
      ZeroOn B.scratch (Code.eval (B.loan t l) *ᵥ ψ) := by
  induction l generalizing ψ with
  | nil => simpa [loan] using hs
  | cons j l ih =>
    obtain ⟨hj,hl⟩ := List.nodup_cons.mp hl
    obtain ⟨h₁,h₂⟩ := borrow_clean t (B.disjoint j) (h j List.mem_cons_self) hs
    have he (i : I) (hi : i ∈ l) : Negative (B.donor i)
        (Code.eval (borrow t (B.disjoint j)) *ᵥ ψ) := by
      have hij : i ≠ j := fun e => hj (e ▸ hi)
      exact (h i (List.mem_cons_of_mem _ hi)).preserved (B.apart_attach hij) _
    obtain ⟨h₃,h₄⟩ := ih hl he h₂
    rw [loan, List.flatMap_cons, Code.eval_append, ← mulVec_mulVec]
    refine ⟨fun i hi => ?_,h₄⟩
    rcases List.mem_cons.mp hi with rfl | hi
    · exact B.loan_preserves t hj h₁
    exact h₃ i hi

theorem collect_clean [Fintype I] [Address I] (t : Fin w) {ψ : Bits W → ℂ}
    (h : ∀ i, Negative (B.donor i) ψ) (hs : ZeroOn B.scratch ψ) :
    ZeroOn (B.outputs t) (Code.eval (B.collect t) *ᵥ ψ) ∧
      ZeroOn B.scratch (Code.eval (B.collect t) *ᵥ ψ) := by
  have he := B.loan_clean t (Address.nodup _) (fun i _ => h i) hs
  exact ⟨fun i => he.1 i (by simp),he.2⟩

end Bank
end CoulombDynamics.Workspace.Borrow
