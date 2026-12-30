module

public import CoulombDynamics.Leaf.Padding

/-!
# Scaled blocks from reversible path operations

Each constructor carries the concrete address maps and proves its matrix
identity. Products multiply the normalization, equal-scale selectors add
it, and a wider binary register costs a factor two.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Frame

structure Scaled (ι α : Type*) [DecidableEq ι] [Fintype α] (a : ℝ) (X : Matrix ι ι ℂ) where
  path : Channel ι α
  eval : a • path.matrix = X

namespace Scaled

variable {ι α β : Type*} [DecidableEq ι] [Fintype α] [Fintype β]
  {a b : ℝ} {X Y : Matrix ι ι ℂ}

def zero (ι α : Type*) [DecidableEq ι] [Fintype α] (a : ℝ) :
    Scaled ι α a 0 := ⟨Channel.zero ι α, by simp⟩

def cast (B : Scaled ι α a X) (ha : a = b) (hX : X = Y) : Scaled ι α b Y :=
  ⟨B.path, by rw [← ha, B.eval, hX]⟩

def rename (B : Scaled ι α a X) (e : α ≃ β) : Scaled ι β a X :=
  ⟨B.path.rename e, by rw [Channel.matrix_rename, B.eval]⟩

def balanced (B : Scaled ι α a X) {n P : ℕ} (e : α ≃ Fin n) (hn : 0 < n) (h : n ≤ P) :
    Scaled ι (Fin P) (2*a) X :=
  ⟨B.path.balanced e hn h, by
    rw [Channel.matrix_balanced, smul_smul, show 2*a*(1/2) = a by ring, B.eval]⟩

def mul [Fintype ι] (B : Scaled ι α a X) (C : Scaled ι β b Y) :
    Scaled ι (β × α) (a*b) (X*Y) :=
  ⟨B.path.mul C.path, by
    rw [Channel.matrix_mul, ← smul_smul, ← Matrix.mul_smul, ← Matrix.smul_mul, B.eval, C.eval]⟩

def select {Z : β → Matrix ι ι ℂ} [Nonempty β] (F : ∀ i, Scaled ι α a (Z i)) :
    Scaled ι (β × α) (Fintype.card β * a) (∑ i, Z i) :=
  ⟨Channel.select (fun i => (F i).path), by
    rw [Channel.matrix_select, average, smul_smul, mul_right_comm,
      mul_inv_cancel₀ (show (Fintype.card β : ℝ) ≠ 0 by positivity), one_mul, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => (F i).eval⟩

def binarySelect [DecidableEq α] [Nonempty α] {Z : β → Matrix ι ι ℂ} [Nonempty β] (F : ∀ i, Scaled ι α a (Z i))
    {d P : ℕ} (e : β ≃ Fin d) (hd : 0 < d) (h : d ≤ P) :
    Scaled ι (Fin P × α) (2 * (d * a)) (∑ i, Z i) := by
  let encode := Slots.repeated e hd h
  let widened := Channel.select (fun _ : Fin (P/d) => (select F).path)
  let address : Slots (Fin (P/d) × β × α) (Fin P × α) :=
    { pack := (Equiv.prodAssoc _ _ _).symm.toEmbedding.trans
        (Function.Embedding.prodMap encode.pack (Function.Embedding.refl α))
      read x := ((encode.read x.1).1, (encode.read x.1).2, x.2)
      read_pack x := by simp [encode.read_pack] }
  let t : ℝ := P / (2 * (((P/d : ℕ):ℝ) * d))
  have hc := Slots.copies_pos hd h
  have hp := hd.trans_le h
  have ht : ‖(t:ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by unfold t; positivity)]
    apply (div_le_one (by positivity)).mpr
    exact_mod_cast Slots.copies_half hd h
  refine ⟨((widened.pad address).scale t ht), ?_⟩
  have hs (c : ℝ) (X : Matrix ι ι ℂ) : (c:ℂ) • X = c • X := by ext; simp [Complex.real_smul]
  have he := (select F).eval
  have he' : Fintype.card β = d := (Fintype.card_congr e).trans (Fintype.card_fin _)
  rw [Channel.matrix_scale, hs, Channel.matrix_pad, ← he]
  simp only [widened, Channel.raw_select, Finset.sum_const, Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul ℝ, Channel.matrix, Fintype.card_prod, Fintype.card_fin,
    he', Nat.cast_mul, smul_smul]
  congr 1
  unfold t
  field_simp

def attenuate (B : Scaled ι α a X) (z : ℂ) (hz : ‖z‖ ≤ 1) : Scaled ι α a (z • X) :=
  ⟨B.path.scale z hz, by rw [Channel.matrix_scale, smul_comm, B.eval]⟩

def relax (B : Scaled ι α a X) (ha : 0 ≤ a) (hab : a ≤ b) (hb : 0 < b) :
    Scaled ι α b X :=
  ⟨B.path.scale (a/b : ℝ) (by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact (div_le_one hb).mpr hab), by
    have hs (c : ℝ) (M : Matrix ι ι ℂ) : (c:ℂ) • M = c • M := by ext; simp [Complex.real_smul]
    rw [Channel.matrix_scale, hs, smul_smul, mul_div_cancel₀ _ hb.ne', B.eval]⟩

def filter (B : Scaled ι α a X) (f : ι → ι → ℂ) (hf : ∀ i j, ‖f i j‖ ≤ 1) :
    Scaled ι α a (Matrix.of fun i j => f i j * X i j) :=
  ⟨B.path.filter f hf, by
    ext i j
    rw [Matrix.smul_apply, Channel.matrix_filter, ← mul_smul_comm,
      ← Matrix.smul_apply, B.eval, Matrix.of_apply]⟩

end Scaled
end CoulombDynamics.Leaf
