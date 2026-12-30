module

public import CoulombDynamics.Uniform.Coefficients.Law

/-!
# Exact conditional probabilities including empty tails
-/

@[expose] public section
namespace CoulombDynamics.Uniform.Coefficients

open CoulombDynamics.Partition Formula

open Finset

variable {B A K n m t : ℕ} {d : ℕ → Formula}

def suffix (d : ℕ → Formula) (n m : ℕ) :=
  Formula.total (fun i => if m ≤ i then d i else natural 0) (n+1)

def conditional (d : ℕ → Formula) (n m : ℕ) :=
  (d m).div ((d m).add (suffix d n (m+1)))

theorem suffix_value (d : ℕ → Formula) (n m : ℕ) :
    (suffix d n m).eval.value = Wall.tail n (fun i => (d i).eval.value) m := by
  rw [suffix,eval_total,Wall.tail]
  have he : Ico m (n+1) = (range (n+1)).filter (fun i => m ≤ i) := by
    ext i
    simp [and_comm]
  rw [he,sum_filter]
  apply sum_congr rfl
  intro i _
  split <;> simp_all

theorem conditional_value (d : ℕ → Formula) (n m : ℕ) :
    (conditional d n m).eval.value =
      (d m).eval.value / ((d m).eval.value + Wall.tail n (fun i => (d i).eval.value) (m+1)) := by
  rw [conditional,eval_div,eval_add,suffix_value]

theorem suffix_cost (h : ∀ i, (d i).cost ≤ t) (n m : ℕ) :
    (suffix d n m).cost ≤ 1+(n+1)*(t+2) := by
  apply cost_total _ (b:=t+1)
  intro i _
  split
  · exact (h i).trans (Nat.le_succ _)
  rw [show (natural 0).cost = 1 by decide]
  omega

theorem conditional_cost (h : ∀ i, (d i).cost ≤ t) (n m : ℕ) :
    (conditional d n m).cost ≤ 2*t+(n+1)*(t+2)+4 := by
  rw [conditional,cost_div,cost]
  have := suffix_cost h n (m+1)
  have := h m
  omega

def selector (B A K : ℕ) (s : Formula) (i : Fin (K+1)) :=
  conditional (entry B A K s) (K+1) i.val

def selectorCost (B A K t : ℕ) :=
  let u := lawCost B A K t
  2*u+(K+1+1)*(u+2)+4

theorem selector_cost (B A K : ℕ) (s : Formula) (i : Fin (K+1)) :
    (selector B A K s i).cost ≤ selectorCost B A K s.cost :=
  conditional_cost (entry_cost B A K s) _ _

theorem selector_correct (L : SignalPlan K) (s : Formula)
    (hc : ∀ i, L.coeff i = weight B A K i.val) (hs : s.eval.value = L.scale)
    (i : Fin (K+1)) :
    (selector B A K s i).eval.value =
    (Wall.coin (Wall.distribution (selectLaw L.coeff L.scale))
      (Wall.distribution_nonneg (selectLaw_nonneg L.coeff L.scale L.nonneg L.fits)) i).val := by
  have hd : (fun j => (entry B A K s j).eval.value) =
      Wall.distribution (selectLaw L.coeff L.scale) := by
    funext j
    rw [entry_value,hs,← funext hc]
  rw [selector,conditional_value,hd,congrFun hd i.val]
  rfl

end CoulombDynamics.Uniform.Coefficients
