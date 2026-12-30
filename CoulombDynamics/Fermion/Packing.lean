module

public import CoulombDynamics.Fermion.Exchange

/-!
# A packing with enough unused plane waves

All occupied and companion packets lie in one spin sector of the positive
octant. Its complement contains at least half of the full orbital space.
-/

@[expose] public section

noncomputable section

open Finset
open CoulombDynamics.Model (Record Lattice idx modes)

namespace CoulombDynamics.Fermion

variable {m n g d M W : ℕ} {s : Fin g} {o w : Lattice}

theorem Inside.subset (ho : Inside m W o) (s : Fin g) : box m s o W ⊆ box m s 0 m := by
  intro a ha
  obtain ⟨ht,hh⟩ := mem_box.mp ha
  refine mem_box.mpr ⟨ht, fun i => ?_⟩
  have := ho i
  have := hh i
  simp only [Pi.zero_apply]
  omega

theorem spare_records (s : Fin g) (hn : 2 * n ≤ g * modes m) :
    ∃ e : Fin n ↪ Record m g, ∀ i, e i ∉ box m s 0 m := by
  have hg : 1 ≤ g := by have := s.isLt; omega
  have h₁ : 2 * m ^ 3 ≤ modes m * g := by
    calc
      _ ≤ (2 * m) ^ 3 := by nlinarith [Nat.zero_le (m ^ 3)]
      _ ≤ modes m := Nat.pow_le_pow_left (by omega) _
      _ ≤ _ := Nat.le_mul_of_pos_right _ hg
  have hb : Inside m m 0 := fun i => by simp
  have h₂ : Fintype.card (Fin n) ≤ Fintype.card ↥((box m s 0 m)ᶜ) := by
    rw [Fintype.card_fin, Fintype.card_coe, Finset.card_compl, Model.card_record, hb.card]
    rw [Nat.mul_comm g] at hn
    omega
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le h₂
  exact ⟨f.trans (Function.Embedding.subtype _), fun i => Finset.mem_compl.mp (f i).2⟩

/-- The origin of each occupied packet on a dilated grid. -/
def origin (W : ℕ) (a : Grid d) : Lattice := fun i => ↑(pitch * W * (a i).val)

theorem origin_inside (W : ℕ) (a : Grid d) :
    Inside (pitch*d*W) W (origin W a) ∧
    Inside (pitch*d*W) W (adjacent (origin W a) W) := by
  have h (i : Fin 3) : origin W a i + 2 * (W : ℤ) ≤ ↑(pitch*d*W) := by
    have hi : pitch * W * ((a i).val + 1) ≤ pitch * d * W := by
      rw [mul_right_comm pitch d W]
      exact Nat.mul_le_mul_left _ (a i).isLt
    unfold origin
    rw [Nat.mul_add, Nat.mul_one] at hi
    unfold pitch at hi ⊢
    omega
  constructor
  · intro i
    have := h i
    exact ⟨Nat.cast_nonneg _, by omega⟩
  intro i
  have h₁ : 0 ≤ origin W a i := Nat.cast_nonneg _
  have h₂ := h i
  unfold adjacent
  split <;> omega

theorem origin_apart (W : ℕ) {a b : Grid d} (hab : a ≠ b) :
    Apart W (origin W a) (origin W b) := by
  obtain ⟨i,hi⟩ : ∃ i, a i ≠ b i := by
    by_contra! h
    exact hab (funext h)
  have hstep (x y : Grid d) (h : x i < y i) :
      origin W x i + pitch * (W : ℤ) ≤ origin W y i := by
    have he := Nat.mul_le_mul_left (pitch * W) (show (x i).val + 1 ≤ (y i).val from h)
    rw [Nat.mul_add, Nat.mul_one] at he
    unfold origin
    exact_mod_cast he
  exact ⟨i, (lt_or_gt_of_ne hi).imp (hstep a b) (hstep b a)⟩

/-- The finite geometric data used for a determinant. -/
structure Packing (n m g k M W : ℕ) where
  spin : Fin g
  corner : Fin k → Lattice
  inside : ∀ i, Inside M W (corner i)
  neighbor : ∀ i, Inside M W (adjacent (corner i) W)
  apart : ∀ i j, i ≠ j → Apart W (corner i) (corner j)
  width_pos : 0 < W
  cutoff : M ≤ m
  count : k ≤ n
  spectator : Fin n ↪ Record m g
  outside : ∀ i, spectator i ∉ box m spin 0 m

theorem packing_exists (hg : 0 < g) (hn : 2*n ≤ g * modes m) (hd : d^3 ≤ n)
    (hW : 0 < W) (hm : pitch*d*W ≤ m) :
    Nonempty (Packing n m g (d^3) (pitch*d*W) W) := by
  let e : Fin (d^3) ≃ Grid d := Fintype.equivOfCardEq (by rw [grid_card, Fintype.card_fin])
  obtain ⟨f,hf⟩ := spare_records ⟨0,hg⟩ hn
  exact ⟨⟨⟨0,hg⟩, fun i => origin W (e i), fun i => (origin_inside W (e i)).1,
    fun i => (origin_inside W (e i)).2,
    fun _ _ h => origin_apart W (e.injective.ne h), hW, hm, hd, f, hf⟩⟩

end CoulombDynamics.Fermion
