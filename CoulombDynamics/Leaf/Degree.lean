module

public import CoulombDynamics.Leaf.Positions

/-!
# Fixed degree registers on a packed support

The cap on connected support size is applied before expanding the
commutator signs. Consequently a zero branch above the cap costs no
mass even though many of its individual signed paths may be nonzero.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Frame

abbrev Token (m J q : ℕ) :=
  (Position q × Position q) × Choice q × Fin 2 × Stage m J

abbrev Tapes (m J q k : ℕ) := Fin k → Token m J q

def interleave (m J q k : ℕ) :
    Assignment (Position q) k × Coins m J q k ≃ Tapes m J q k :=
  (Equiv.prodCongr (Equiv.refl _) (Equiv.arrowProdEquivProdArrow _ _ _).symm).trans
    (Equiv.arrowProdEquivProdArrow _ _ _).symm

def extendTapes (m J q k : ℕ) (hk : k ≤ q) :
    Tapes m J q (q-k) × Tapes m J q k ≃ Tapes m J q q :=
  (Fin.appendEquiv _ _).trans
    (Equiv.arrowCongr (finCongr (Nat.sub_add_cancel hk)) (Equiv.refl _))

variable {ι α β τ ρ V : Type*} {N m J q k : ℕ} {a b : ℝ}
  {X : Matrix ι ι ℂ} {pack : β → V} {s : Finset V}

def Scaled.inPicture [Fintype α] [DecidableEq ι] [Fintype ι] (B : Scaled ι α a X)
    (E : ι → ℝ) (d t : ℝ) :
    Scaled ι α (d⁻¹ * a) (normalized (kinetic E) X d t) := by
  let R := B.filter (fun i j => gapPhase d t (E i - E j)) (fun _ _ => (gapPhase_norm _ _ _).le)
  refine ((R.attenuate (-Complex.I) (by simp)).factor d⁻¹).cast rfl ?_
  ext i j
  rw [normalized_kinetic_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.of_apply,
    smul_eq_mul]

def Scaled.extendTapes [DecidableEq ι]
    (B : Scaled ι (Assignment (Position q) k × Coins m J q k) a X) (hk : k ≤ q) :
    Scaled ι (Tapes m J q q) a X :=
  ((B.rename (interleave m J q k)).unused (Tapes m J q (q-k))).rename
    (Leaf.extendTapes _ _ _ _ hk)

variable [Fintype β] [DecidableEq β] [DecidableEq V]
  [Fintype τ] [DecidableEq τ] [Fintype ρ]
  {label : τ → β} {skew : Bool} {Y : Matrix (τ → ρ) (τ → ρ) ℂ}
  {F : Table β (τ → ρ) k}

theorem contributions_small (h : TableLaw label F Y b skew)
    (hz : contributions pack s F ≠ 0) : s.card ≤ k+1 := by
  obtain ⟨e,he,hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
  have hs := (Finset.mem_filter.mp he).2
  rw [← hs]
  exact Finset.card_image_le.trans (h.support_size hne).2

def supportCost (N v : ℕ) := reserve N ^ (v-1)

theorem supportCost_pos (hN : 1 ≤ N) (v : ℕ) : 0 < supportCost N v :=
  pow_pos (reserve_pos hN) _

omit [DecidableEq V] in
theorem degrees_le (hN : 1 ≤ N) (hav : 0 ≤ a) (ha : a ≤ reserve N)
    (hv : s.card ≤ k+1) : a^k ≤ supportCost N s.card := by
  apply (pow_le_pow_left₀ hav ha k).trans
  exact pow_le_pow_of_le_one (reserve_pos hN).le (reserve_le hN) (by omega)

variable [DecidableEq ρ]

/-- Test the size of the selected support, then sample the endpoint assignments. -/
def degreeBlock {c : ℝ} (hc : 0 < c) (L : Lookup (Position q) pack s)
    (h : TableLaw label F Y b skew)
    (P : ∀ w, Scaled (τ → ρ) (Coins m J q k) (c * (4 * rate m J (chosenScale N m J q))^k)
      (F w)) (hN : 1 ≤ N) (hq : 32 ≤ q) (hJ : 1 ≤ J) (hk : k ≤ q) :
    Scaled (τ → ρ) (Tapes m J q q) (c * supportCost N s.card) (contributions pack s F) := by
  by_cases hs : s.card ≤ k+1
  · let R := (L.path P).extendTapes hk
    have ha := (assignmentRatio_pos (m := m) (q := q) hJ (chosenScale_ge hN hJ m q)).le
    let Z := R.cast (b := c * (assignmentRatio m J q (chosenScale N m J q))^k)
      (by rw [assignmentRatio, mul_left_comm, ← mul_pow]) rfl
    exact Z.relax (mul_nonneg hc.le (pow_nonneg ha _))
      (mul_le_mul_of_nonneg_left
        (degrees_le hN ha (assignmentRatio_le hq hJ hN) hs) hc.le)
      (mul_pos hc (supportCost_pos hN _))
  · have hz : contributions pack s F = 0 := by
      by_contra hn
      exact hs (contributions_small h hn)
    exact (Scaled.zero _ _ _).cast rfl hz.symm

end CoulombDynamics.Leaf
