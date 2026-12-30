module

public import CoulombDynamics.Workspace.Routing.Port

/-!
# Correctness and word bounds for bitonic endpoint lookup
-/

@[expose] public section
namespace CoulombDynamics.Workspace.Routing.Port

open CoulombDynamics.Uniform.Machine

variable {k i j a b v fuel : ℕ} {x y : State}

structure Reaches (b : ℕ) (x : State) (fuel v : ℕ) : Prop where
  result : (step code)^[fuel] x = done v
  limited : ∀ t ≤ fuel, ∀ r, ((step code)^[t] x) r ≤ b

theorem prepend (hx : ∀ r, x r ≤ b) (hs : step code x = y) (hr : Reaches b y fuel v) :
    Reaches b x (fuel+1) v := by
  constructor
  · rw [Function.iterate_succ_apply,hs,hr.result]
  rintro (_|t) ht r
  · exact hx r
  rw [Function.iterate_succ_apply,hs]
  exact hr.limited t (by omega) r

theorem stutter (h : v ≤ b) (t : ℕ) : Reaches b (done v) t v := by
  have he (m : ℕ) : (step code)^[m] (done v) = done v := by
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply,terminal,ih]
  refine ⟨he t,fun m _ r => ?_⟩
  rw [he]
  cases r <;> simp [done,h]

theorem start_le (mode up s : Bool) (hb : a+2^(k+1) ≤ b) (hj : j ≤ b)
    (hi : i < 2^k) (r : Reg) : start mode up s k j i a r ≤ b := by
  rw [pow_succ] at hb
  have h : k < 2^k := Nat.lt_two_pow_self
  have he (u : Bool) : u.toNat ≤ 1 := by cases u <;> decide
  cases r <;> simp only [start] <;> first | omega | exact (he _).trans (by omega)

theorem merged (up s : Bool) (hb : a+2^(k+1) ≤ b) (hj : j ≤ k) (hi : i < 2^k) :
    Reaches b (start false up s k j i a) (k+1) (a + mergeWire k up j i s) := by
  induction k generalizing a j i with
  | zero =>
    have : j = 0 := by omega
    subst j
    refine prepend (start_le _ _ _ hb (by omega) hi) (finish_step ..) (stutter ?_ _)
    unfold initialWire
    split <;> omega
  | succ k ih =>
    have h₁ : k+1 < 2^(k+1) := Nat.lt_two_pow_self
    have h₂ : a + 2^(k+1) * 2 ≤ b := by rwa [← pow_succ]
    have hl := start_le false up s hb (by omega : j ≤ b) hi
    cases j with
    | zero =>
      refine prepend hl (finish_step ..) (stutter ?_ _)
      unfold initialWire
      split <;> omega
    | succ j =>
      rw [mergeWire]
      by_cases h : i < 2^k
      · rw [ite_eq_left h]
        exact prepend hl (merge_step_left _ _ _ h _) (ih (by omega) (by omega) h)
      rw [ite_eq_right h,← Nat.add_assoc]
      refine prepend hl (merge_step_right _ _ _ (by omega) _) (ih (by omega) (by omega) ?_)
      rw [pow_succ] at hi
      omega

theorem sorted (up s : Bool) (hb : a+2^(k+1) ≤ b) (hL : layerCount k ≤ b)
    (hj : j < layerCount k) (hi : i < 2^k) :
    Reaches b (start true up s k j i a) (k+2) (a + sortWire k up j i s) := by
  induction k generalizing a j i up with
  | zero =>
    have : j = 0 := by unfold layerCount at hj; omega
    subst j
    exact prepend (start_le _ _ _ hb (by omega) hi) (enter_merge up s a (by decide) i)
      (merged _ _ hb (by decide) hi)
  | succ k ih =>
    have h₀ : layerCount (k+1) = layerCount k + (k+2) := by
      unfold layerCount
      rw [show (k+1+1)*(k+1+2) = (k+1)*(k+2)+2*(k+2) by ring]
      omega
    have h₂ : a + 2^(k+1)*2 ≤ b := by rwa [← pow_succ]
    have hl := start_le true up s hb (by omega : j ≤ b) hi
    rw [sortWire]
    by_cases h : j < layerCount k
    · rw [ite_eq_left h]
      by_cases hr : i < 2^k
      · rw [ite_eq_left hr]
        exact prepend hl (sort_step_left _ _ _ h hr) (ih _ (by omega) (by omega) h hr)
      rw [ite_eq_right hr,← Nat.add_assoc]
      refine prepend hl (sort_step_right _ _ _ h (by omega)) (ih _ (by omega) (by omega) h ?_)
      rw [pow_succ] at hi
      omega
    rw [ite_eq_right h]
    exact prepend hl (enter_merge _ _ _ (show layerCount k ≤ j by omega) i)
      (merged _ _ hb (show j-layerCount k ≤ k+1 by omega) hi)

theorem layerBound (k : ℕ) : layerCount k ≤ 2^(2*k+4) := by
  have hk : k+2 < 2^(k+2) := Nat.lt_two_pow_self
  unfold layerCount
  refine (Nat.div_le_self _ _).trans ?_
  rw [show 2*k+4 = (k+2)+(k+2) by omega,pow_add]
  exact Nat.mul_le_mul (by omega) (by omega)

theorem port (up s : Bool) (i : Index k) (j : Fin (sort k up).length) :
    let x := start true up s k j.val i.val 0
    ((step code)^[k+2] x) .base = endpoint ((sort k up).get j) i s ∧
      Bounded code x (k+2) (2*k+4) := by
  have hh := sorted (a:=0) up s (by
    rw [zero_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)) (layerBound k)
    (j.isLt.trans_eq (sort_count k up)) i.isLt
  refine ⟨?_,hh.limited⟩
  rw [hh.result,zero_add,sortWire_eq up _ j.isLt]
  rfl

end CoulombDynamics.Workspace.Routing.Port
