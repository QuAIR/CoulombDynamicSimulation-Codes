module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Workspace.Borrow.SingleCall

/-!
# Only a specified subset of pairs has to be antisymmetric

The promised pairs occupy the last complete positions of the array.
All other positions can be routed as pairs without a sign assumption.
Stability implies that a suffix of idle pairs still consists entirely
of promised pairs. The optional single record is never permuted.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Borrow

open Execution
variable {n h k u m w : ℕ} {X β : Type}

theorem idle_displacement [Fintype X] [DecidableEq X] {s : Fin n → Routing.Guard X m}
    {z : Bits X} {π : Equiv.Perm (Fin n)} (hs : Routing.Stable s z π) (i : Fin n) :
    i.val ≤ (π i).val + Routing.loadOf s z := by
  obtain ⟨i,hi⟩ := i
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    have hi' : i < n := by omega
    specialize ih hi'
    by_cases h : i + 1 ≤ Routing.loadOf s z
    · exact h.trans (Nat.le_add_left _ _)
    have he : π ⟨i,hi'⟩ < π ⟨i+1,hi⟩ :=
      hs.ordered (by simp) (by simp; omega)
    simp only [Fin.lt_def] at he
    simp only at ih ⊢
    omega

def lastPairs (hh : h ≤ n/2) : Fin h ↪ Fin (n/2) where
  toFun i := ⟨n/2 - h + i.val,by omega⟩
  inj' := by intro i j he; apply Fin.ext; simpa using he

def completePairs (n : ℕ) : Fin (n/2) × Bool ↪ Fin n := pairs 0 (by omega)

abbrev FrontRows (n u : ℕ) := (Fin u × Bool) ⊕ Fin (n%2)

def frontRows (hu : u ≤ n/2) : FrontRows n u ↪ Fin n where
  toFun
    | .inl (i,b) => completePairs n (Fin.castLE hu i,b)
    | .inr i => ⟨2*(n/2)+i.val,by omega⟩
  inj' := by
    rintro (⟨i,b⟩|i) (⟨j,d⟩|j) he
    · simpa using (completePairs n).injective he
    · have hi := congrArg Fin.val he
      cases b <;> simp [completePairs,pairs] at hi <;> omega
    · have hi := congrArg Fin.val he
      cases d <;> simp [completePairs,pairs] at hi <;> omega
    · exact congrArg Sum.inr (Fin.ext (by simpa using he))

theorem frontRows_count (n u : ℕ) : Fintype.card (FrontRows n u) = 2*u+n%2 := by
  simp [FrontRows,mul_comm]

theorem frontRows_apart (hh : h ≤ n/2) (hu : u ≤ n/2) (hs : h+u ≤ n/2) :
    Apart (frontRows hu) (subpairs (completePairs n) (lastPairs hh)) := by
  rintro (⟨i,b⟩|i) ⟨j,d⟩ he
  · have h₁ : Fin.castLE hu i = lastPairs hh j :=
      congrArg Prod.fst ((completePairs n).injective he)
    have h₂ := congrArg Fin.val h₁
    simp [lastPairs] at h₂
    omega
  have h₁ := congrArg Fin.val he
  cases d <;> simp [frontRows,subpairs,completePairs,pairs,lastPairs] at h₁ <;> omega

theorem singleton_out (i : Fin (n%2)) :
    (⟨2*(n/2)+i.val,by omega⟩ : Fin n) ∉ Set.range (completePairs n) := by
  rintro ⟨⟨j,b⟩,he⟩
  have h := congrArg Fin.val he
  cases b <;> simp [completePairs,pairs] at h <;> omega

theorem covered_suffix (D : Type) [Fintype X] [DecidableEq X] [Fintype D] [Address D] [DecidableEq D]
    (r : β ↪ Bits X) (s : Fin (n/2) → Routing.Guard X m)
    (hw : n/2 < 2^w) (hk : 2*k ≤ n) (hh : h ≤ n/2) (hs : h+u ≤ k)
    (hl : ∀ z, Routing.loadOf s (r z) ≤ u) (z : β) (i : Fin h) :
    ∃ j, ∀ b, completePairs n (arrangement r D s hw z (lastPairs hh i),b) =
      pairs (2*(n/2-k)) (show 2*(n/2-k)+2*k ≤ n by omega) (j,b) := by
  let v := arrangement r D s hw z (lastPairs hh i)
  have hi : n/2-h+i.val ≤ v.val + Routing.loadOf s (r z) :=
    idle_displacement (arrangement_stable r D s hw z) (lastPairs hh i)
  have := hl z
  have hu : n/2-k ≤ v.val := by omega
  refine ⟨⟨v.val-(n/2-k),by omega⟩,fun b => ?_⟩
  apply Fin.ext
  change 0 + 2*v.val + b.toNat = 2*(n/2-k) + 2*(v.val-(n/2-k)) + b.toNat
  omega

end CoulombDynamics.Workspace.Borrow
