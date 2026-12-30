module

public import CoulombDynamics.Leaf.Degree

/-!
# Exact local high-cutoff selectors

All retained degrees have a common register layout. A degree selector
and a final phase turn these paths into blocks for each physical
generator before any clock change used for packed records.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Frame CoulombDynamics.Model

variable {ι α V : Type*} {N q n m J g : ℕ} {a κ t : ℝ}

abbrev Paths (m J q : ℕ) := Fin (binarySize q) × Tapes m J q q

def Scaled.degree [DecidableEq ι] [Fintype α] [Nonempty α] [DecidableEq α]
    (hq : 1 ≤ q) {F : ℕ → Matrix ι ι ℂ} (P : ∀ j, j < q → Scaled ι α a (F j)) :
    Scaled ι (Fin (binarySize q) × α) (2 * q * a) (∑ j ∈ Finset.range q, F j) := by
  letI : NeZero q := ⟨by omega⟩
  let R := Scaled.binarySelect (Z := fun j : Fin q => F j)
    (fun j => P j j.isLt) (Equiv.refl _) hq (binarySize_ge _)
  exact R.cast (mul_assoc _ _ _).symm (Fin.sum_univ_eq_sum_range F q)

theorem rotation_weight (ht : t ∈ Set.Icc (0:ℝ) 1) (j : ℕ) : ‖-(t:ℂ)^j‖ ≤ 1 := by
  rw [norm_neg, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht.1]
  exact pow_le_one₀ ht.1 ht.2

variable {σ : Type*} [Fintype σ] [DecidableEq σ] [DecidableEq V]
  {pack : Label n σ → V} {s : Finset V}

def cluster (pack : Label n σ → V) (s : Finset V) (F : GeneratorTable n m g σ) (t : ℝ) :=
  ∑ e ∈ Finset.univ.filter (fun e : Finset (Label n σ) => e.image pack = s), F e t

variable (p : Parameters) (S : Charges σ) (L : Lookup (Position q) pack s)
  (hm : 1 ≤ m) (hκ : 4 ≤ κ * p.side^2)
  (hN : 1 ≤ N) (hq : 32 ≤ q) (hJ : 1 ≤ J)
  (hc : Covers (energy κ : Config n m g → ℝ) (chosenScale N m J q) J)

def rotationBlock (ht : t ∈ Set.Icc (0:ℝ) 1) :
    Scaled (Config n m g) (Paths m J q) (2 * q * supportCost N s.card)
      (cluster pack s (rotationTerms p S κ (chosenScale N m J q) q) t) := by
  classical
  have hD := chosenScale_ge hN hJ m q
  let D := chosenScale N m J q
  let F (j : ℕ) : Op n m g :=
    (-(t : ℂ)^j) • contributions pack s (inverseTable p S κ D j)
  have he : ∑ j ∈ Finset.range q, F j =
      cluster pack s (rotationTerms p S κ D q) t := by
    unfold cluster rotationTerms
    rw [Finset.sum_comm]
    simp only [F, contributions, Finset.smul_sum]
  refine (Scaled.degree (F := F) (by omega : 1 ≤ q) ?_).cast rfl he
  intro j hj
  let K := degreeBlock (c := 1) (by norm_num) L (inverseTable_law p S hκ hD hc j)
    (fun w => (rotationPath p S hm hκ hD hJ hc q j w).cast (one_mul _).symm rfl)
    hN hq hJ (by omega)
  exact (K.attenuate _ (rotation_weight ht j)).cast (one_mul _) rfl

def centralBlock (t : ℝ) :
    Scaled (Config n m g) (Paths m J q) (2 * q * supportCost N s.card)
      (cluster pack s (centralTerms p S κ (chosenScale N m J q) q) t) := by
  classical
  have hD := chosenScale_ge hN hJ m q
  let D := chosenScale N m J q
  let F (j : ℕ) : Op n m g :=
    contributions pack s (centerTable (inverseTable p S κ D) (lowTable p S κ D) j)
  have he : normalized (kinetic (energy κ)) (∑ j ∈ Finset.range q, F j) (D^2) t =
      cluster pack s (centralTerms p S κ D q) t := by
    unfold F contributions
    rw [Finset.sum_comm, normalized_sum]
    rfl
  let R := Scaled.degree (α := Tapes m J q q) (F := F) (by omega : 1 ≤ q)
    (fun j hj => degreeBlock (c := D^2) (by unfold D; positivity) L
      (central_table p S hκ hD hc hJ j)
      (centerPath p S hm hκ hD hJ hc j (by omega : j ≤ q)) hN hq hJ (by omega))
  refine (R.inPicture (energy κ) (D^2) t).cast ?_ he
  have hD' : 0 < D := lt_of_lt_of_le zero_lt_one hD
  field_simp

end CoulombDynamics.Leaf
