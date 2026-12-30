module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Workspace.Borrow.Bank

/-!
# Complete-record donor pairs

An injection chooses disjoint pairs of physical records. The conversion
uses every encoded bit, including the spin field. The promise can be
restricted to these pairs and need not hold for every record exchange.
-/

@[expose] public section
noncomputable section

namespace CoulombDynamics.Workspace.Borrow

open Execution Matrix

variable {w n m g k : ℕ} {I D A α : Type}

/-- Consecutive pairs after an initial offset of unborrowed records. -/
def pairs (base : ℕ) (h : base + 2*k ≤ n) : Fin k × Bool ↪ Fin n where
  toFun i := ⟨base + 2*i.1.val + i.2.toNat, by
    have := i.1.isLt
    cases i.2 <;> simp <;> omega⟩
  inj' := by
    rintro ⟨i,a⟩ ⟨j,b⟩ he
    have h₁ := congrArg Fin.val he
    cases a <;> cases b <;> simp at h₁ ⊢ <;> omega

variable (p : I × Bool ↪ Fin n) (e : Fin w ≃ D)

theorem pair_ne (i : I) : p (i,false) ≠ p (i,true) :=
  p.injective.ne (by simp)

def sites (A : Type) (i : I) : Pair w ↪ Wires n D A where
  toFun
    | .inl j => .inl (p (i,false), e j)
    | .inr j => .inl (p (i,true), e j)
  inj' := by
    rintro (j|j) (k|k) h <;> simp_all [p.injective.eq_iff]

theorem sites_apart (A : Type) {i j : I} (h : i ≠ j) :
    Apart (sites p e A i) (sites p e A j) := by
  rintro (a|a) (b|b) <;> simp [sites, p.injective.eq_iff,h]

def recordsBank (s : Fin (w+1) ↪ A) : Bank I (Wires n D A) w where
  donor := sites p e A
  scratch := s.trans Function.Embedding.inr
  separate := fun _ _ h => sites_apart p e A h
  disjoint := by rintro i (j|j) a <;> simp [sites]

theorem exchange_initial (A : Type) (c : α ↪ Bits D) (i : I) (x : Fin n → α) :
    exchangeAt (sites p e A i) (initial n A c x) =
      initial n A c (x ∘ Equiv.swap (p (i,false)) (p (i,true))) := by
  let f := sites p e A i
  funext j
  rcases j with ⟨j,a⟩|j
  · obtain ⟨u,rfl⟩ := e.surjective a
    by_cases h₁ : j = p (i,false)
    · subst j
      change exchangeAt f _ (f (.inl u)) = _
      rw [exchangeAt, overwrite_inside, initial_record]
      simp only [Function.comp_apply, Equiv.swap_apply_left]
      rfl
    by_cases h₂ : j = p (i,true)
    · subst j
      change exchangeAt f _ (f (.inr u)) = _
      rw [exchangeAt, overwrite_inside, initial_record]
      simp only [Function.comp_apply, Equiv.swap_apply_right]
      rfl
    have hn : Sum.inl (j,e u) ∉ Set.range f := by
      rintro ⟨a|a,ha⟩ <;> simp [f,sites,Ne.symm h₁,Ne.symm h₂] at ha
    rw [exchangeAt, overwrite_outside _ _ _ hn, initial_record, initial_record,
      Function.comp_apply, Equiv.swap_apply_of_ne_of_ne h₁ h₂]
  have hn : Sum.inr j ∉ Set.range f := by rintro ⟨a|a,ha⟩ <;> cases ha
  rw [exchangeAt, overwrite_outside _ _ _ hn, initial_work, initial_work]

def Paired (ψ : (Fin n → α) → ℂ) : Prop :=
  ∀ i x, ψ (x ∘ Equiv.swap (p (i,false)) (p (i,true))) = -ψ x

theorem paired_of_alternating {ψ : (Fin n → α) → ℂ} (h : Fermion.Alternating ψ) :
    Paired p ψ := fun i => h _ _ (pair_ne p i)

variable [Fintype D] [DecidableEq D] [Fintype A] [DecidableEq A] [Fintype α]

omit [DecidableEq D] in
theorem negative_initial (A : Type) [Fintype A] [DecidableEq A] (c : α ↪ Bits D)
    {ψ : (Fin n → α) → ℂ} (h : Paired p ψ) (i : I) :
    Negative (sites p e A i) (encode (initial n A c) *ᵥ ψ) := by
  intro z
  by_cases hz : z ∈ Set.range (initial n A c)
  · obtain ⟨x,rfl⟩ := hz
    rw [exchange_initial, encode_on, encode_on, h]
  have hn : exchangeAt (sites p e A i) z ∉ Set.range (initial n A c) := by
    rintro ⟨x,hx⟩
    apply hz
    refine ⟨x ∘ Equiv.swap (p (i,false)) (p (i,true)),?_⟩
    rw [← exchange_initial p e A c i x, hx]
    exact exchangeAt_twice _ z
  rw [encode_off _ _ hn, encode_off _ _ hz, neg_zero]

omit [DecidableEq D] [DecidableEq A] in
theorem scratch_initial (c : α ↪ Bits D) (s : Fin (w+1) ↪ A)
    (ψ : (Fin n → α) → ℂ) :
    ZeroOn (recordsBank p e s).scratch (encode (initial n A c) *ᵥ ψ) := by
  intro i x hx
  apply encode_off
  rintro ⟨y,rfl⟩
  exact hx rfl

theorem collect_initial [Fintype I] [Address I] (c : α ↪ Bits D) (s : Fin (w+1) ↪ A)
    {ψ : (Fin n → α) → ℂ} (h : Paired p ψ) (t : Fin w) :
    let B := recordsBank p e s
    let φ := Code.eval (B.collect t) *ᵥ (encode (initial n A c) *ᵥ ψ)
    ZeroOn (B.outputs t) φ ∧ ZeroOn B.scratch φ :=
  (recordsBank p e s).collect_clean _ (negative_initial p e A c h) (scratch_initial p e c s ψ)

def width (m g : ℕ) := 3 * Nat.clog 2 (2*m+1) + Nat.clog 2 g

theorem width_pos (g : ℕ) (hm : 1 ≤ m) : 0 < width m g := by
  have h := Nat.clog_pos (b:=2) (n:=2*m+1) (by decide) (by omega)
  unfold width
  omega

def order (m g : ℕ) : Fin (width m g) ≃ RecordWires m g :=
  (finCongr (card_recordWires m g).symm).trans (Address.number _).symm

theorem collect_legal [Fintype I] [Address I] (s : Fin (width m g + 1) ↪ A) (hm : 1 ≤ m)
    {ψ : Model.Config n m g → ℂ} (h : Fermion.Alternating ψ) :
    let B := recordsBank p (order m g) s
    let t : Fin (width m g) := ⟨0, width_pos g hm⟩
    let φ := Code.eval (B.collect t) *ᵥ (encode (legal n m g A) *ᵥ ψ)
    ZeroOn (B.outputs t) φ ∧ ZeroOn B.scratch φ :=
  collect_initial p (order m g) (recordCode m g) s (paired_of_alternating p h) _

end CoulombDynamics.Workspace.Borrow
