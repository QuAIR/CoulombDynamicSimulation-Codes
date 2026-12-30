module

public import CoulombDynamics.Leaf.Lookup

/-!
# Reading two positions and paying for endpoint registers

The chosen support is ordered once. Each occurrence of an edge then
uses two independent addresses and one side bit per endpoint. The bound
retains a geometric reserve after rounding register widths upward.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Frame

abbrev Position (q : ℕ) := Choice q × Bool

variable {α β V : Type*} {pack : β → V} {s : Finset V} {q N m J : ℕ}

def Lookup.options (default : β) (r : α → Option β)
    (hr : ∀ x, pack x ∈ s → ∃! i, r i = some x) : Lookup α pack s where
  read i := (r i).getD default
  valid i := (r i).isSome
  complete x hx := by
    have he (i : α) : ((r i).isSome ∧ (r i).getD default = x) ↔ r i = some x := by
      cases r i <;> simp
    simp_rw [he]
    exact hr x hx

/-- Lookup on singleton or paired records, with padding in either field. -/
def Lookup.positions (default : β) (side : β → Bool) (decode : V → Bool → Option β)
    (hd : ∀ b r x, decode b r = some x ↔ pack x = b ∧ side x = r)
    (order : Fin s.card ≃ ↥s) (hs : s.card ≤ q+1) : Lookup (Position q) pack s := by
  let read (j : Position q) : Option β :=
    if h : j.1.val < s.card then decode (order ⟨j.1.val,h⟩).val j.2 else none
  apply Lookup.options default read
  intro x hx
  let i := order.symm ⟨pack x,hx⟩
  let j : Position q := (Fin.castLE (hs.trans (binarySize_ge _)) i, side x)
  have he : order i = ⟨pack x,hx⟩ := order.apply_symm_apply _
  have hv : j.1.val < s.card := i.isLt
  refine ⟨j, ?_, ?_⟩
  · change read j = some x
    unfold read
    rw [dite_eq_left hv, hd]
    exact ⟨(congrArg Subtype.val he).symm,rfl⟩
  · intro b hb
    unfold read at hb
    split at hb
    next h =>
      have ht := (hd _ _ _).mp hb
      have hi : (⟨b.1.val,h⟩ : Fin s.card) = i := order.injective
        (Subtype.ext (ht.1.symm.trans (congrArg Subtype.val he).symm))
      exact Prod.ext (Fin.ext (congrArg (fun u : Fin s.card => u.val) hi)) ht.2.symm
    · contradiction

theorem binarySize_upper (hq : 1 ≤ q) : binarySize (q+1) ≤ 2*q := by
  have hc : 0 < Nat.clog 2 (q+1) := Nat.clog_pos (by decide) (by omega)
  have hl := Nat.pow_pred_clog_lt_self 2 (show 1 < q+1 by omega)
  have hh := Nat.le_of_lt_succ hl
  unfold binarySize
  conv_lhs => rw [← Nat.succ_pred_eq_of_pos hc, pow_succ, mul_comm]
  exact Nat.mul_le_mul_left _ hh

theorem position_upper (hq : 1 ≤ q) :
    (Fintype.card (Position q) : ℝ) ≤ 2 * labelWidth q := by
  have hp : Fintype.card (Position q) ≤ 2 * (2*q+1) := by
    simp only [Position, Choice, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    have := binarySize_upper hq
    omega
  unfold labelWidth
  exact_mod_cast hp

def assignmentRatio (m J q : ℕ) (D : ℝ) :=
  (Fintype.card (Position q) : ℝ)^2 * (4 * rate m J D)

theorem assignmentRatio_pos {D : ℝ} (hJ : 1 ≤ J) (hD : 1 ≤ D) :
    0 < assignmentRatio m J q D := by
  have hp := rate_pos hJ hD m
  unfold assignmentRatio
  positivity

theorem assignmentRatio_base {D : ℝ} (hq : 32 ≤ q) (hJ : 1 ≤ J) (hD : 1 ≤ D) :
    assignmentRatio m J q D ≤ 4 * (errorBase m J q / D) := by
  have hp := rate_pos hJ hD m
  calc
    _ ≤ (2 * labelWidth q)^2 * (4 * rate m J D) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact pow_le_pow_left₀ (by positivity) (position_upper (by omega)) _
    _ = 128 * (degreeBase m J q / D) := by
      unfold rate contact degreeBase
      ring
    _ ≤ (4*((q:ℝ)+1)) * (degreeBase m J q / D) := by
      have h := degreeBase_pos m hJ q
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have hq' : (32:ℝ) ≤ q := by exact_mod_cast hq
      linarith
    _ = _ := by unfold errorBase; ring

def reserve (N : ℕ) : ℝ := 1 / (4096 * N)

theorem reserve_pos (hN : 1 ≤ N) : 0 < reserve N := by unfold reserve; positivity

theorem reserve_le (hN : 1 ≤ N) : reserve N ≤ 1 := by
  have h : (1 : ℝ) ≤ N := by exact_mod_cast hN
  unfold reserve
  exact (div_le_one (by positivity)).mpr (by linarith)

theorem assignmentRatio_le (hq : 32 ≤ q) (hJ : 1 ≤ J) (hN : 1 ≤ N) :
    assignmentRatio m J q (chosenScale N m J q) ≤ reserve N := by
  apply (assignmentRatio_base hq hJ (chosenScale_ge hN hJ m q)).trans_eq
  have h := errorBase_pos m hJ q
  unfold chosenScale reserve
  field_simp
  ring

end CoulombDynamics.Leaf
