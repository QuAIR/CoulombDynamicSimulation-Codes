module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Partition.Internal
public import CoulombDynamics.Partition.Selector
public import CoulombDynamics.Partition.SeedCircuit
public import CoulombDynamics.Leaf.Hadamard

/-!
# Coherent seed and interpolation signal

The retained field coefficients are bit strings prepared by a parallel
Hadamard layer. Averaging is the clean block of selection over these same
bit strings. The interpolation sign and the two padding labels reside in
a second register, disjoint from the activation label.
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition

open Execution ColorWord
open scoped Matrix Matrix.Norms.L2Operator Classical

variable {ι Ω J : Type} [Fintype ι] [DecidableEq ι]
  [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] [Fintype J] [DecidableEq J]

def seedInput (ι Ω : Type) [Fintype Ω] [DecidableEq ι] : Matrix (ι × Ω) ι ℂ :=
  prepare 1 (fun _ => (Fintype.card Ω : ℝ)⁻¹)

theorem seedInput_gram : (seedInput ι Ω)ᴴ * seedInput ι Ω = 1 := by
  apply prepare_gram _ _ (by simp) (fun _ => by positivity)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ (by positivity)]

omit [Fintype ι] in
/-- The signal amplitude is the corresponding entry of the generated gate list. -/
theorem seedInput_hadamard (W : Type) [Fintype W] [Address W] [DecidableEq W] (i j : ι) (a : Bits W) :
    seedInput ι (Bits W) (i, a) j =
      Code.eval (Leaf.hadamardAll W) a 0 * (1 : Matrix ι ι ℂ) i j := by
  rw [Leaf.hadamardAll_zero]
  simp [seedInput, prepare, stack, Real.sqrt_inv]

omit [Nonempty Ω] in
theorem seedInput_select (W : Ω → Matrix ι ι ℂ) :
    (seedInput ι Ω)ᴴ * Matrix.blockDiagonal W * seedInput ι Ω = mean Ω _ W := by
  rw [seedInput, prepare_select _ _ _ (fun _ => by positivity),
    mean_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one, Complex.coe_smul]

def doubleInput (ι Ω : Type) [Fintype Ω] [DecidableEq ι] (d : J → ℝ) (a : ℝ) :=
  prepare (seedInput ι Ω) (selectLaw d a)

def doubleSelect (d : J → ℝ) (W : J → Ω → Matrix ι ι ℂ) :=
  selector d (fun j => Matrix.blockDiagonal (W j))

theorem doubleInput_gram (d : J → ℝ) (a : ℝ) (ha : 0 ≤ a)
    (hd : a * (∑ j, |d j|) ≤ 1) :
    (doubleInput ι Ω d a)ᴴ * doubleInput ι Ω d a = 1 :=
  prepare_gram _ _ seedInput_gram (selectLaw_nonneg d a ha hd) (selectLaw_sum d a)

omit [Nonempty Ω] in
theorem doubleSelect_unitary (d : J → ℝ) (W : J → Ω → Matrix ι ι ℂ)
    (hw : ∀ j w, W j w ∈ Matrix.unitaryGroup ι ℂ) :
    (doubleSelect d W)ᴴ * doubleSelect d W = 1 :=
  selector_unitary _ _ (fun j => blockDiagonal_gram _ (fun w => (hw j w).1))

omit [Nonempty Ω] in
theorem doubleSelect_block (d : J → ℝ) (W : J → Ω → Matrix ι ι ℂ)
    (a : ℝ) (ha : 0 ≤ a) (hd : a * (∑ j, |d j|) ≤ 1) :
    (doubleInput ι Ω d a)ᴴ * doubleSelect d W * doubleInput ι Ω d a =
      (a : ℂ) • ∑ j, d j • mean Ω _ (W j) := by
  rw [doubleInput, doubleSelect, selector_block _ _ _ _ ha hd]
  simp only [seedInput_select, Complex.coe_smul]

namespace Seed.BinaryField

variable (D : BinaryField) {V : Type} [Fintype V] [DecidableEq V]
  {Q P : ℕ} [NeZero Q] {ξ R T : ℝ} {G : Table V ι}

abbrev SeedBits (Q P : ℕ) := Bits (Fin (2 * Q * P) × Fin D.digits)

def weights (Q : ℕ) (j : Fin (innerCount Q)) : ℝ :=
  weight (32 * Q) (64 * Q) (innerCount Q) j.val

def branchBits (Q P : ℕ) [NeZero Q] (z : V → D.carrier) (R T : ℝ)
    (G : Table V ι) (j : Fin (innerCount Q)) (a : D.SeedBits Q P) :=
  branch Q P (colorNode (32 * Q) (64 * Q) j.val) D.index z R T G
    (D.coefficients (2 * Q * P) a)

omit [DecidableEq V] in
theorem mean_branchBits (Q P : ℕ) [NeZero Q] (z : V → D.carrier) (R T : ℝ)
    (G : Table V ι) (j : Fin (innerCount Q)) :
    mean _ _ (D.branchBits Q P z R T G j) =
      mean _ _ (branch Q P (colorNode (32 * Q) (64 * Q) j.val) D.index z R T G) := by
  let e := D.coefficients (2 * Q * P)
  rw [mean_apply, mean_apply, Fintype.card_congr e]
  exact congrArg (_ • ·) (Fintype.sum_equiv e _ _ (fun _ => rfl))

/-- Exact local item in a simultaneous recovery with the physical branch width. -/
def nodeItem (Q P : ℕ) [NeZero Q] (z : V → D.carrier) (R T : ℝ) (G : Table V ι) : Item where
  data := ι
  signal := (ι × D.SeedBits Q P) × (Fin (innerCount Q) ⊕ Bool)
  W := doubleSelect (weights Q) (D.branchBits Q P z R T G)
  E := doubleInput ι _ (weights Q) (amplitude Q)
  M := nodeMatrix (32 * Q) (64 * Q) (innerCount Q) Q P D.index z R T G
  U := path G T
  width := ⌊2 * R⌋₊

/-- Derive every local recovery premise from the generator and seed parameters. -/
theorem nodeItem_valid {z : V → D.carrier} (hz : Function.Injective z)
    (hg : Smooth G) (hG : Bounded ⌊2 * R⌋₊ P ξ T G) (hP : 1 ≤ P)
    (hQ : 4 ≤ Q) (hξ : 0 ≤ ξ) (hξ' : ξ ≤ 1 / 256) (hT : 0 ≤ T) (ht : T ≤ step Q)
    (hR : 64 * Q * maxColors Q ≤ R) (hv : Fintype.card V ≤ Load.cap Q R)
    (hw : requirement ⌊2 * R⌋₊ (maxColors Q) Q ≤ 2 ^ D.digits)
    {w : ℝ} (hw' : (⌊2 * R⌋₊ : ℝ) ≤ w) :
    Item.Valid (amplitude Q) (nodeAllowance Q (maxColors Q)) w (D.nodeItem Q P z R T G) := by
  have hp := inner_palette hQ
  have ha : 0 ≤ amplitude Q := by unfold amplitude; positivity
  have hc : amplitude Q * (∑ j, |weights Q j|) ≤ 1 :=
    inner_selector_fits hp.base hp.count (by omega)
  refine ⟨doubleSelect_unitary _ _ (fun j _ => branch_unitary _ _ _ _ _ _ _ hg _),
    doubleInput_gram _ _ ha hc, ?_, (hg.path_unitary T).1,
    inner_node_error D.index hz hg hG hP hQ hξ hξ' hT ht hR hv hw, hw'⟩
  exact (doubleSelect_block (weights Q) (D.branchBits Q P z R T G) _ ha hc).trans
    (by
      simp only [nodeItem, nodeMatrix, weights, D.mean_branchBits]
      rfl)

end Seed.BinaryField

end CoulombDynamics.Partition
