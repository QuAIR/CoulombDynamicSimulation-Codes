module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Workspace.Logic

/-!
# Bounded iterations on fixed-width registers

The input of every update is retained as garbage by the forward pass.
Consequently a loop and its entire history can be reversed at linear
cost in its iteration count.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Network

open Execution

variable {I O S : Type} [Fintype I] [DecidableEq I] [Fintype O] [Address O] [DecidableEq O]
  [Fintype S] [Address S] [DecidableEq S] {w : ℕ}

/-- Compute an update, keep the incoming state in parallel, then wire the resulting state. -/
def update (p : Network S O) (f : S → S ⊕ O) : Network S S :=
  ((route id).fork p).thenNet (route f)

@[simp] theorem run_update (p : Network S O) (f : S → S ⊕ O) (x : Bits S) :
    (update p f).run x = Sum.elim x (p.run x) ∘ f := rfl

@[simp] theorem size_update (p : Network S O) (f : S → S ⊕ O) :
    (update p f).size = p.size + 3*Fintype.card S + Fintype.card O := by
  simp only [update, size_thenNet, size_fork, size_route, Fintype.card_sum]
  omega

def passes (f : Fin w → Network S S) : (k : ℕ) → k ≤ w → Network S S
  | 0, _ => route id
  | k+1, h => (passes f k (Nat.le_of_succ_le h)).thenNet (f ⟨k,h⟩)

def loop (f : Fin w → Network S S) : Network S S := passes f w le_rfl

theorem loop_invariant (f : Fin w → Network S S) (x : Bits S)
    (P : ℕ → Bits S → Prop) (h : P 0 x)
    (step : ∀ i : Fin w, ∀ y, P i.val y → P (i.val + 1) ((f i).run y)) :
    P w ((loop f).run x) := by
  have aux (k : ℕ) (hk : k ≤ w) : P k ((passes f k hk).run x) := by
    induction k with
    | zero => exact h
    | succ k ih => exact step ⟨k,hk⟩ _ (ih (Nat.le_of_succ_le hk))
  exact aux _ le_rfl

theorem size_loop (f : Fin w → Network S S) {B : ℕ} (hb : ∀ i, (f i).size ≤ B) :
    (loop f).size ≤ Fintype.card S + w*(B + Fintype.card S) := by
  have aux (k : ℕ) (hk : k ≤ w) :
      (passes f k hk).size ≤ Fintype.card S + k*(B + Fintype.card S) := by
    induction k with
    | zero => simp [passes]
    | succ k ih =>
      have := ih (Nat.le_of_succ_le hk)
      rw [passes, size_thenNet, Nat.succ_mul]
      have hi := hb ⟨k,hk⟩
      omega
  exact aux _ le_rfl

/-- Independently compute each bit. This form also covers empty words. -/
def bundle : {w : ℕ} → (Fin w → Network I Unit) → Network I (Fin w)
  | 0, _ => constant I 0
  | w+1, f => ((f 0).fork (bundle (fun i : Fin w => f i.succ))).thenNet
      (route (Fin.cases (.inl ()) Sum.inr))

@[simp] theorem run_bundle (f : Fin w → Network I Unit) (x : Bits I) (i : Fin w) :
    (bundle f).run x i = (f i).run x () := by
  induction w with
  | zero => exact i.elim0
  | succ w ih =>
    cases i using Fin.cases with
    | zero => rw [bundle]; rfl
    | succ i =>
      rw [bundle]
      exact ih (fun j => f j.succ) i

theorem size_bundle (f : Fin w → Network I Unit) {B : ℕ} (hb : ∀ i, (f i).size ≤ B) :
    (bundle f).size ≤ w*(B + w + 1) := by
  induction w with
  | zero => simp [bundle]
  | succ w ih =>
    specialize ih (fun i => f i.succ) (fun _ => hb _)
    rw [bundle, size_thenNet, size_fork, size_route, Fintype.card_sum, Fintype.card_unit,
      Fintype.card_fin, Fintype.card_fin]
    have := hb 0
    nlinarith

/-- A multiplexer with one shared selector. -/
def select (b : I) (p q : Fin w → I) : Network I (Fin w) :=
  bundle fun i => chooseBit (bit b) (bit (p i)) (bit (q i))

@[simp] theorem run_select (b : I) (p q : Fin w → I) (x : Bits I) :
    (select b p q).run x = if x b = 1 then x ∘ p else x ∘ q := by
  funext i
  by_cases h : x b = 1 <;> simp [select, h]

theorem size_select (b : I) (p q : Fin w → I) :
    (select b p q).size ≤ w*(19 + w + 1) := by
  apply size_bundle
  intro i
  simp

end CoulombDynamics.Workspace.Network
