module

public import CoulombDynamics.Workspace.Sampling.Active
public import CoulombDynamics.Workspace.Sampling.Count

/-!
# Two population counts for each candidate sample time
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Sampling

open Execution Leaf Network

open Grid

variable {p b c : ℕ}

def slot (p b c : ℕ) (i : Fin (p+1)) : Network (CoinWires p b c) (Fin b) :=
  route fun t => .inr (.inl (i,t))

theorem read_slot (i : Fin (p+1)) (x : Bits (CoinWires p b c)) :
    value ((slot p b c i).run x) = ((coinEquiv p b c x).2.1 i).val := rfl

@[simp] theorem size_slot (p b c : ℕ) (i : Fin (p+1)) : (slot p b c i).size = b := by
  simp [slot]

def test (p b c : ℕ) (strict : Bool) (j i : Fin (p+1)) : Network (CoinWires p b c) Unit :=
  (active Sum.inl i).times
    (if strict then (((slot p b c j).fork (slot p b c i)).thenNet (ge b)).negate
      else ((slot p b c i).fork (slot p b c j)).thenNet (ge b))

def pred (s : Bool) := if s then gt else atLeast

theorem run_test (s : Bool) (j i : Fin (p+1)) (x : Bits (CoinWires p b c)) :
    ((test p b c s j i).run x ()).val =
      let u := coinEquiv p b c x
      if i.val < order (p+1) u.1 ∧ pred s (u.2.1 j).val (u.2.1 i).val then 1 else 0 := by
  have hu : x ∘ Sum.inl = (coinEquiv p b c x).1 := rfl
  have he (P Q : Prop) [Decidable P] [Decidable Q] :
      ((if P then (1:Bit) else 0) * (if Q then 1 else 0)).val =
        if P ∧ Q then 1 else 0 := by
    by_cases hp : P <;> by_cases hq : Q <;> simp [hp,hq]
  have hn (a b : ℕ) : (if b ≤ a then (1:Bit) else 0)+1 = if a < b then 1 else 0 := by
    rcases lt_or_ge a b with h|h
    · simp [h,not_le.mpr h]
    · simp [h,not_lt.mpr h]
  cases s <;> simp only [test,run_times,run_active,hu,run_negate,run_thenNet,
    run_fork,run_ge,read_slot,pred,gt,atLeast,decide_eq_true_eq,Bool.false_eq_true,
    ite_false,ite_true]
  · exact he _ _
  · erw [hn]
    exact he _ _

def tally (p b c : ℕ) (s : Bool) (j : Fin (p+1)) :=
  population (p+1) (test p b c s j) (List.ofFn id)

theorem run_tally (s : Bool) (j : Fin (p+1)) (x : Bits (CoinWires p b c)) :
    value ((tally p b c s j).run x) =
      let u := coinEquiv p b c x
      ((sample u.2.1).take (order (p+1) u.1)).countP (pred s (u.2.1 j).val) := by
  rw [tally, value_population _ x _ (by rw [List.length_ofFn]; exact Nat.lt_two_pow_self)]
  simp only [List.map_ofFn,List.sum_ofFn,Function.comp_apply,id_eq,run_test,sample,count_take]

theorem size_test (p b c : ℕ) (s : Bool) (j i : Fin (p+1)) :
    (test p b c s j i).size ≤ 8*(p+1)+13*b^2+76*b+19 := by
  have he := size_active (Sum.inl : Fin (p+1) → CoinWires p b c) i
  have := size_ge b
  cases s <;> simp only [test,size_times,size_negate,size_thenNet,size_fork,size_slot,
    Fintype.card_sum,Fintype.card_fin,Bool.false_eq_true,ite_true,ite_false] <;> omega

def tallyCost (p b : ℕ) :=
  p+1 + (p+1)*(8*(p+1)+13*b^2+76*b+19+13*(p+1)^2+87*(p+1)+7)

theorem size_tally (p b c : ℕ) (s : Bool) (j : Fin (p+1)) :
    (tally p b c s j).size ≤ tallyCost p b := by
  simpa only [tally,tallyCost,List.length_ofFn] using
    (size_population (w := p+1) _ (size_test p b c s j) (List.ofFn id))

end CoulombDynamics.Workspace.Sampling
