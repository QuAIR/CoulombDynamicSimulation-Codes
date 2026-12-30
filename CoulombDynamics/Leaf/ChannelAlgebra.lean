module

public import CoulombDynamics.Leaf.Channel

/-!
# Compositional path addresses

An external branch selector is carried through unchanged. In a product,
the second enumerator sees the intermediate momentum produced by the
first. Reverse enumeration runs those maps in the opposite order.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator


namespace Channel

variable {ι α β : Type*}

def select (K : β → Channel ι α) : Channel ι (β × α) where
  forward x :=
    let y := (K x.2.1).forward (x.1,x.2.2)
    (y.1, x.2.1, y.2)
  backward x :=
    let y := (K x.2.1).backward (x.1,x.2.2)
    (y.1, x.2.1, y.2)
  amp x := (K x.2.1).amp (x.1,x.2.2)
  inverse x h := by
    dsimp only
    rw [(K _).inverse _ h]
  bound x := (K _).bound _

def mul (K : Channel ι α) (L : Channel ι β) : Channel ι (β × α) where
  forward x :=
    let y := L.forward (x.1,x.2.1)
    let z := K.forward (y.1,x.2.2)
    (z.1, y.2, z.2)
  backward z :=
    let y := K.backward (z.1,z.2.2)
    let x := L.backward (y.1,z.2.1)
    (x.1, x.2, y.2)
  amp x := K.amp ((L.forward (x.1,x.2.1)).1, x.2.2) * L.amp (x.1,x.2.1)
  inverse x h := by
    dsimp only
    rw [K.inverse _ (left_ne_zero_of_mul h), L.inverse _ (right_ne_zero_of_mul h)]
  bound x := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (L.bound _)).trans (K.bound _)

/-- Multipliers are evaluated on output and input in matrix order. -/
def filter (K : Channel ι α) (f : ι → ι → ℂ) (h : ∀ i j, ‖f i j‖ ≤ 1) :
    Channel ι α where
  forward := K.forward
  backward := K.backward
  amp x := f (K.forward x).1 x.1 * K.amp x
  inverse x hx := K.inverse x (right_ne_zero_of_mul hx)
  bound x := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (K.bound _)).trans (h _ _)

def scale (K : Channel ι α) (c : ℂ) (hc : ‖c‖ ≤ 1) : Channel ι α :=
  K.filter (fun _ _ => c) (fun _ _ => hc)

def rename (K : Channel ι α) (e : α ≃ β) : Channel ι β where
  forward x := (Equiv.prodCongr (Equiv.refl ι) e)
    (K.forward ((Equiv.prodCongr (Equiv.refl ι) e.symm) x))
  backward x := (Equiv.prodCongr (Equiv.refl ι) e)
    (K.backward ((Equiv.prodCongr (Equiv.refl ι) e.symm) x))
  amp x := K.amp (x.1,e.symm x.2)
  inverse x hx := by
    simp [Prod.map, K.inverse (x.1,e.symm x.2) hx]
  bound _ := K.bound _

variable [Fintype α] [Fintype β] [DecidableEq ι]

theorem raw_select (K : β → Channel ι α) : (select K).raw = ∑ j, (K j).raw := by
  ext i j
  simp [Matrix.sum_apply, Fintype.sum_prod_type, select]

theorem matrix_select (K : β → Channel ι α) :
    (select K).matrix = average fun j => (K j).matrix := by
  simp only [matrix, raw_select, average, Fintype.card_prod, Nat.cast_mul,
    ← Finset.smul_sum, smul_smul, _root_.mul_inv_rev]
  rw [mul_comm]

theorem raw_mul [Fintype ι] (K : Channel ι α) (L : Channel ι β) :
    (K.mul L).raw = K.raw * L.raw := by
  ext i j
  rw [Matrix.mul_apply, raw_apply, Fintype.sum_prod_type]
  simp_rw [raw_apply, Finset.mul_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset ι))]
  apply Finset.sum_congr rfl
  intro b _
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  simp [mul, ite_mul]
  rfl

theorem matrix_mul [Fintype ι] (K : Channel ι α) (L : Channel ι β) :
    (K.mul L).matrix = K.matrix * L.matrix := by
  rw [matrix, raw_mul, matrix, matrix, Fintype.card_prod, Nat.cast_mul,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, _root_.mul_inv_rev]

theorem raw_filter (K : Channel ι α) (f : ι → ι → ℂ) (h : ∀ i j, ‖f i j‖ ≤ 1) (i j : ι) :
    (K.filter f h).raw i j = f i j * K.raw i j := by
  rw [raw_apply, raw_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  by_cases he : (K.forward (j,a)).1 = i <;> simp [filter, he]

theorem matrix_filter (K : Channel ι α) (f : ι → ι → ℂ) (h : ∀ i j, ‖f i j‖ ≤ 1) (i j : ι) :
    (K.filter f h).matrix i j = f i j * K.matrix i j := by
  rw [matrix, matrix, Matrix.smul_apply, Matrix.smul_apply, raw_filter, mul_smul_comm]

theorem matrix_scale (K : Channel ι α) (c : ℂ) (hc : ‖c‖ ≤ 1) :
    (K.scale c hc).matrix = c • K.matrix := by
  ext i j
  rw [scale, matrix_filter, Matrix.smul_apply, smul_eq_mul]

theorem matrix_rename (K : Channel ι α) (e : α ≃ β) :
    (K.rename e).matrix = K.matrix := by
  ext i j
  rw [matrix, matrix, Fintype.card_congr e, Matrix.smul_apply, Matrix.smul_apply, raw_apply,
    raw_apply, ← Equiv.sum_comp e]
  simp [rename]

end Channel
end CoulombDynamics.Leaf
