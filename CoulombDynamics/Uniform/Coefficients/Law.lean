module

public import CoulombDynamics.Uniform.Coefficients.Weights
public import CoulombDynamics.Partition.SignalPlan

/-!
# Finite labels for every branch of the selection law
-/

@[expose] public section
namespace CoulombDynamics.Uniform.Coefficients

open CoulombDynamics.Partition Formula

variable {B A K i : ℕ}

def totalMass (B A K : ℕ) :=
  Formula.total (fun i => (coefficient B A K i).abs) K

def law (B A K : ℕ) (s : Formula) : Fin K ⊕ Bool → Formula
  | .inl j => s.mul (coefficient B A K j.val).abs
  | .inr _ => ((natural 1).sub (s.mul (totalMass B A K))).div (natural 2)

def readLabel (K : ℕ) (i : Fin (K+1+1)) : Fin K ⊕ Bool :=
  if h : 2 ≤ i.val then .inl ⟨i.val-2,by omega⟩ else .inr (decide (i.val = 0))

def entry (B A K : ℕ) (s : Formula) (i : ℕ) :=
  if hi : i < K+1+1 then law B A K s (readLabel K ⟨i,hi⟩) else natural 0

theorem totalMass_value (B A K : ℕ) :
    (totalMass B A K).eval.value = ∑ i : Fin K, |weight B A K i.val| := by
  simp only [totalMass,eval_total,eval_abs,coefficient_value]
  rw [← Fin.sum_univ_eq_sum_range]

theorem law_value (B A K : ℕ) (s : Formula) (i : Fin K ⊕ Bool) :
    (law B A K s i).eval.value =
      selectLaw (fun j : Fin K => weight B A K j.val) s.eval.value i := by
  cases i <;> simp [law,selectLaw,totalMass_value]

theorem readLabel_eq (K : ℕ) (i : Fin (K+1+1)) : readLabel K i = (Wall.order K).symm i := by
  apply (Wall.order K).injective
  rw [Equiv.apply_symm_apply]
  ext
  unfold readLabel
  split
  · rw [Wall.order_inl]
    simp only
    omega
  · by_cases h : i.val = 0
    · rw [decide_eq_true h,Wall.order_true,h]
    rw [decide_eq_false h,Wall.order_false]
    omega

theorem entry_value (B A K : ℕ) (s : Formula) (i : ℕ) :
    (entry B A K s i).eval.value =
      Wall.distribution (selectLaw (fun j : Fin K => weight B A K j.val) s.eval.value) i := by
  rw [entry,Wall.distribution]
  split
  · rw [law_value,readLabel_eq]
  simp

def lawCost (B A K t : ℕ) := t + (K+1)*(weightCost B A K+2)+10

theorem mass_cost (B A K : ℕ) :
    (totalMass B A K).cost ≤ 1+K*(weightCost B A K+2) := by
  apply cost_total _ (b:=weightCost B A K+1)
  intro i hi
  rw [cost]
  exact Nat.succ_le_succ (coefficient_cost _ _ hi)

theorem law_cost (B A K : ℕ) (s : Formula) (i : Fin K ⊕ Bool) :
    (law B A K s i).cost ≤ lawCost B A K s.cost := by
  unfold lawCost
  rw [Nat.succ_mul]
  cases i with
  | inl j =>
    rw [law,cost,cost]
    have := coefficient_cost B A j.isLt
    omega
  | inr k =>
    rw [law,cost_div,cost_sub,cost,show (natural 1).cost = 1 by decide,
      show (natural 2).cost = 2 by decide]
    have := mass_cost B A K
    omega

theorem entry_cost (B A K : ℕ) (s : Formula) (i : ℕ) :
    (entry B A K s i).cost ≤ lawCost B A K s.cost := by
  rw [entry]
  split
  · exact law_cost _ _ _ _ _
  rw [show (natural 0).cost = 1 by decide,lawCost]
  omega

end CoulombDynamics.Uniform.Coefficients
