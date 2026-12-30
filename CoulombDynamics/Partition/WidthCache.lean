module

public import CoulombDynamics.Partition.Schedule

/-!
# Four possible rounded widths for each pair of call counts

For the forward and inverse reservations use a common denominator 2Q.
Their factors are at most 2/3. Thus an accumulated rounding discrepancy
of at most three units stays within three units after another split.
The center of the interval depends only on the two counts of compressed
calls. No path through the recursive tree is enumerated.
-/

@[expose] public section

namespace CoulombDynamics.Partition.WidthCache

open Schedule

variable {Q S f i x m n a b Y : ℕ}

theorem rounded (hn : 0 < n) :
    m ≤ n * (m ⌈/⌉ n) ∧ n * (m ⌈/⌉ n) ≤ m+n := by
  refine ⟨(ceilDiv_le_iff_le_mul hn).mp le_rfl,?_⟩
  rw [Nat.ceilDiv_eq_add_pred_div]
  exact (Nat.mul_div_le _ _).trans (Nat.sub_le _ _)

theorem forward_estimate (hQ : 128 ≤ Q) (x : ℕ) :
    (Q+3)*x ≤ 2*Q * forwardWidth Q x ∧
    2*Q * forwardWidth Q x ≤ (Q+3)*x + 2*Q := by
  have h : 0 < 2*Q := by omega
  have hs := (ceilDiv_le_iff_le_mul h).mpr
    (Nat.mul_le_mul_right x (by omega : Q+3 ≤ 2*Q))
  rw [forwardWidth,min_eq_right hs]
  exact rounded h

theorem inverse_estimate (hQ : 128 ≤ Q) (x : ℕ) :
    4*x ≤ 2*Q * inverseWidth Q x ∧ 2*Q * inverseWidth Q x ≤ 4*x + 2*Q := by
  have h : 0 < Q := by omega
  have hs := (ceilDiv_le_iff_le_mul h).mpr (Nat.mul_le_mul_right x (by omega : 2 ≤ Q))
  rw [inverseWidth,min_eq_right hs,Nat.mul_assoc]
  obtain ⟨hl,hu⟩ := rounded (m := 2*x) h
  omega

/-- The unrounded width is the fraction with these integers. -/
def numerator (Q S f i : ℕ) := S * (Q+3)^f * 4^i
def denominator (Q f i : ℕ) := (2*Q)^(f+i)

def center (Q S f i : ℕ) := numerator Q S f i / denominator Q f i

structure Fits (Q S f i x : ℕ) : Prop where
  positive : 0 < x
  root : x ≤ S
  lower : numerator Q S f i ≤ denominator Q f i * x
  upper : denominator Q f i * x ≤ numerator Q S f i + 3 * denominator Q f i

theorem Fits.start (Q : ℕ) (h : 0 < S) : Fits Q S 0 0 S := by
  constructor <;> simp [numerator,denominator,h]

theorem denominator_pos (hQ : 128 ≤ Q) (f i : ℕ) : 0 < denominator Q f i := by
  unfold denominator
  positivity

theorem Fits.radius (h : Fits Q S f i x) (hQ : 128 ≤ Q) :
    center Q S f i ≤ x ∧ x ≤ center Q S f i + 3 := by
  let u := numerator Q S f i
  let v := denominator Q f i
  have hv : 0 < v := denominator_pos hQ _ _
  have hu : u ≤ v*x := h.lower
  have ht : v*x ≤ u + 3*v := h.upper
  change u / v ≤ x ∧ x ≤ u / v + 3
  constructor
  · exact (Nat.div_le_div_right hu).trans (by rw [Nat.mul_div_cancel_left _ hv])
  have hb : x ≤ (u+3*v)/v := (Nat.le_div_iff_mul_le hv).mpr (by rw [Nat.mul_comm]; exact ht)
  rwa [Nat.add_mul_div_right _ _ hv] at hb

theorem rounded_step (h : Fits Q S f i x)
    (ha : 0 < a) (hab : 3*a ≤ 2*b) (hy : Y ≤ x)
    (hl : a*x ≤ b*Y) (hu : b*Y ≤ a*x + b) :
    0 < Y ∧ Y ≤ S ∧
    numerator Q S f i * a ≤ denominator Q f i * b * Y ∧
    denominator Q f i * b * Y ≤ numerator Q S f i * a + 3*(denominator Q f i * b) := by
  let u := numerator Q S f i
  let v := denominator Q f i
  refine ⟨Nat.pos_of_mul_pos_left ((Nat.mul_pos ha h.positive).trans_le hl),hy.trans h.root,?_,?_⟩
  · calc
      _ ≤ v*x*a := Nat.mul_le_mul_right a h.lower
      _ = v*(a*x) := by ring
      _ ≤ v*(b*Y) := Nat.mul_le_mul_left v hl
      _ = _ := by rw [Nat.mul_assoc]
  calc
    _ = v*(b*Y) := by rw [Nat.mul_assoc]
    _ ≤ v*(a*x+b) := Nat.mul_le_mul_left v hu
    _ = (v*x)*a+v*b := by ring
    _ ≤ (u+3*v)*a+v*b := Nat.add_le_add_right (Nat.mul_le_mul_right a h.upper) _
    _ = u*a+v*(3*a)+v*b := by ring
    _ ≤ u*a+v*(2*b)+v*b := Nat.add_le_add_right
      (Nat.add_le_add_left (Nat.mul_le_mul_left v hab) _) _
    _ = _ := by change _ = u*a+3*(v*b); ring

theorem Fits.forward (h : Fits Q S f i x) (hQ : 128 ≤ Q) :
    Fits Q S (f+1) i (forwardWidth Q x) := by
  obtain ⟨hl,hu⟩ := forward_estimate hQ x
  obtain ⟨hp,hs,ha,hb⟩ := rounded_step h (by omega : 0 < Q+3)
    (by omega : 3*(Q+3) ≤ 2*(2*Q)) (min_le_left _ _) hl hu
  have hu' : numerator Q S (f+1) i = numerator Q S f i * (Q+3) := by
    unfold numerator; rw [pow_succ]; ring
  have hv' : denominator Q (f+1) i = denominator Q f i * (2*Q) := by
    unfold denominator; rw [show f+1+i = f+i+1 by omega,pow_succ]
  refine ⟨hp,hs,?_,?_⟩ <;> rw [hu',hv'] <;> assumption

theorem Fits.inverse (h : Fits Q S f i x) (hQ : 128 ≤ Q) :
    Fits Q S f (i+1) (inverseWidth Q x) := by
  obtain ⟨hl,hu⟩ := inverse_estimate hQ x
  obtain ⟨hp,hs,ha,hb⟩ := rounded_step h (by decide : 0 < 4)
    (by omega : 3*4 ≤ 2*(2*Q)) (min_le_left _ _) hl hu
  have hu' : numerator Q S f (i+1) = numerator Q S f i * 4 := by
    unfold numerator; rw [pow_succ]; ring
  have hv' : denominator Q f (i+1) = denominator Q f i * (2*Q) := by
    unfold denominator; rw [← Nat.add_assoc,pow_succ]
  refine ⟨hp,hs,?_,?_⟩ <;> rw [hu',hv'] <;> assumption

def count (warm f : ℕ) := if warm = 0 then f+1 else f

theorem count_le (warm f : ℕ) : count warm f ≤ f+1 := by unfold count; split <;> omega

theorem Fits.nextF (h : Fits Q S f i x) (hQ : 128 ≤ Q) (warm : ℕ) :
    Fits Q S (count warm f) i (Schedule.nextF Q warm x) := by
  unfold count Schedule.nextF
  split
  · exact h.forward hQ
  exact h

theorem Fits.nextI (h : Fits Q S f i x) (hQ : 128 ≤ Q) (warm : ℕ) :
    Fits Q S f (count warm i) (Schedule.nextI Q warm x) := by
  unfold count Schedule.nextI
  split
  · exact h.inverse hQ
  exact h

end CoulombDynamics.Partition.WidthCache
