module

public import CoulombDynamics.Workspace.Routing.Bitonic

/-!
# Dynamic permutation of the comparison network

All switch decisions depend only on the keys. The resulting permutation
specifies the original row at each final location, independently of the
payload or any change to the payload after routing.
-/

@[expose] public section
noncomputable section

namespace CoulombDynamics.Workspace.Routing

open Execution

variable {k : ℕ}

def flag (a b : ℕ) : Bit := if b ≤ a then 1 else 0

def flags (e : Layer k) (x : Rows (k+1) ℕ) : Rows k Bit :=
  fun i => flag (x (e (.inl i))) (x (e (.inr i)))

def flipPair (f : Rows k Bit) : Index k ⊕ Index k → Index k ⊕ Index k
  | .inl i => if f i = 1 then .inr i else .inl i
  | .inr i => if f i = 1 then .inl i else .inr i

theorem flipPair_twice (f : Rows k Bit) : Function.Involutive (flipPair f) := by
  rintro (i|i) <;> by_cases h : f i = 1 <;> simp [flipPair,h]

def exchange (e : Layer k) (x : Rows (k+1) ℕ) : Equiv.Perm (Index (k+1)) :=
  e.symm.trans (((flipPair_twice (flags e x)).toPerm _).trans e)

theorem exchange_low (e : Layer k) (x : Rows (k+1) ℕ) (i : Index k) :
    exchange e x (e (.inl i)) =
      if flags e x i = 1 then e (.inr i) else e (.inl i) := by
  simp [exchange,Function.Involutive.coe_toPerm,flipPair,apply_ite e]

theorem exchange_high (e : Layer k) (x : Rows (k+1) ℕ) (i : Index k) :
    exchange e x (e (.inr i)) =
      if flags e x i = 1 then e (.inl i) else e (.inr i) := by
  simp [exchange,Function.Involutive.coe_toPerm,flipPair,apply_ite e]

theorem sift_exchange (e : Layer k) (x : Rows (k+1) ℕ) :
    sift e x = x ∘ exchange e x := by
  funext j
  obtain ⟨i|i,rfl⟩ := e.surjective j
  · rw [sift_first,Function.comp_apply,exchange_low]
    by_cases h : x (e (.inr i)) ≤ x (e (.inl i))
    · simp [flags,flag,h]
    simp [flags,flag,h,min_eq_left (le_of_not_ge h)]
  rw [sift_second,Function.comp_apply,exchange_high]
  by_cases h : x (e (.inr i)) ≤ x (e (.inl i))
  · simp [flags,flag,h]
  simp [flags,flag,h,max_eq_right (le_of_not_ge h)]

def route : List (Layer k) → Rows (k+1) ℕ → Equiv.Perm (Index (k+1))
  | [], _ => Equiv.refl _
  | e :: l, x => (route l (sift e x)).trans (exchange e x)

theorem pass_route (l : List (Layer k)) (x : Rows (k+1) ℕ) :
    pass l x = x ∘ route l x := by
  induction l generalizing x with
  | nil => rfl
  | cons e l ih =>
    rw [pass_cons,ih,route]
    exact congrArg (fun z => z ∘ route l (sift e x)) (sift_exchange e x)

def rank (x : Rows (k+1) ℕ) := (route (sort k true) x).symm

theorem rank_mono (x : Rows (k+1) ℕ) : Monotone (x ∘ (rank x).symm) := by
  have h : Monotone (pass (sort k true) x) := sort_correct true x
  rw [pass_route] at h
  exact h

theorem rank_lt (x : Rows (k+1) ℕ) {i j : Index (k+1)} (h : x i < x j) :
    rank x i < rank x j := (rank_mono x).reflect_lt (by simpa)

theorem rank_address (a : Equiv.Perm (Index (k+1))) :
    rank (fun i => (a i).val) = a := by
  let x := fun i => (a i).val
  have hs : StrictMono (a ∘ (rank x).symm) :=
    (show Monotone (a ∘ (rank x).symm) from rank_mono x).strictMono_of_injective
      (a.injective.comp (rank x).symm.injective)
  have he : a ∘ (rank x).symm = id := hs.eq_id
  apply Equiv.ext
  intro i
  have hi := congrFun he (rank x i)
  simpa [x] using hi.symm

def stableKey (x : Rows k ℕ) (i : Index k) := x i * 2^k + i.val

theorem stable_lt (x : Rows (k+1) ℕ) {i j : Index (k+1)} :
    stableKey x i < stableKey x j ↔ x i < x j ∨ (x i = x j ∧ i < j) := by
  unfold stableKey
  rcases lt_trichotomy (x i) (x j) with h|h|h
  · have hm := Nat.mul_le_mul_right (2^(k+1)) h
    rw [Nat.succ_mul] at hm
    omega
  · rw [h]; simp
  have hm := Nat.mul_le_mul_right (2^(k+1)) h
  rw [Nat.succ_mul] at hm
  omega

theorem stable_rank (x : Rows (k+1) ℕ) {i j : Index (k+1)} :
    rank (stableKey x) i < rank (stableKey x) j ↔ x i < x j ∨ (x i = x j ∧ i < j) := by
  refine ⟨fun h => ?_,fun h => rank_lt _ ((stable_lt x).mpr h)⟩
  by_contra! hn
  by_cases he : i = j
  · subst j; exact lt_irrefl _ h
  have hle : x j < x i ∨ x j = x i ∧ j < i := by
    rcases lt_or_eq_of_le hn.1 with hlt|heq
    · exact Or.inl hlt
    exact Or.inr ⟨heq,lt_of_le_of_ne (hn.2 heq.symm) (Ne.symm he)⟩
  have hr := rank_lt _ ((stable_lt x (i := j) (j := i)).mpr hle)
  exact lt_asymm h hr

end CoulombDynamics.Workspace.Routing
