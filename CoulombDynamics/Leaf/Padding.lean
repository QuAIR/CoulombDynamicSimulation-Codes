module

public import CoulombDynamics.Leaf.ChannelAlgebra

/-!
# Fixed-width addresses without a size-dependent loss

A contiguous prefix of the register holds whole copies of a smaller
alphabet. The incomplete last copy is rejected. The number of accepted
addresses is at least half the register size for every valid alphabet.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator


structure Slots (α β : Type*) where
  pack : α ↪ β
  read : β → α
  read_pack : ∀ x, read (pack x) = x

namespace Slots

variable {α β γ : Type*} {n P : ℕ}

def trans (s : Slots α β) (t : Slots β γ) : Slots α γ where
  pack := s.pack.trans t.pack
  read x := s.read (t.read x)
  read_pack x := by simp [t.read_pack, s.read_pack]

def exact (e : α ≃ β) : Slots α β where
  pack := e.toEmbedding
  read := e.symm
  read_pack := e.symm_apply_apply

def initial (hn : 0 < n) (h : n ≤ P) : Slots (Fin n) (Fin P) where
  pack := Fin.castLEEmb h
  read x := ⟨x.val % n, Nat.mod_lt _ hn⟩
  read_pack x := Fin.ext (Nat.mod_eq_of_lt x.isLt)

theorem copies_pos (hn : 0 < n) (h : n ≤ P) : 0 < P/n := Nat.div_pos h hn

theorem copies_half (hn : 0 < n) (h : n ≤ P) : P ≤ 2*((P/n)*n) := by
  have hl : n ≤ P/n * n := Nat.le_mul_of_pos_left _ (copies_pos hn h)
  have hr := Nat.mod_lt P hn
  have he := Nat.mod_add_div P n
  rw [Nat.mul_comm n] at he
  omega

def repeated (e : α ≃ Fin n) (hn : 0 < n) (h : n ≤ P) :
    Slots (Fin (P/n) × α) (Fin P) :=
  (exact ((Equiv.prodCongr (Equiv.refl (Fin (P/n))) e).trans finProdFinEquiv)).trans
    (initial (Nat.mul_pos (copies_pos hn h) hn) (Nat.div_mul_le_self _ _))

end Slots

namespace Channel

variable {ι α β : Type*} [DecidableEq β] (K : Channel ι α)

/-- Both directions preserve the copy index by packing it with the address. -/
def pad (s : Slots α β) : Channel ι β where
  forward x :=
    let y := K.forward (x.1,s.read x.2)
    (y.1, s.pack y.2)
  backward x :=
    let y := K.backward (x.1,s.read x.2)
    (y.1, s.pack y.2)
  amp x := if s.pack (s.read x.2) = x.2 then K.amp (x.1,s.read x.2) else 0
  inverse x h := by
    split at h
    next he =>
      dsimp only
      rw [s.read_pack, K.inverse _ h]
      simp only [he]
    · contradiction
  bound x := by split; exact K.bound _; simp

variable [Fintype α] [Fintype β] [DecidableEq ι]

theorem raw_pad (s : Slots α β) : (K.pad s).raw = K.raw := by
  ext i j
  rw [raw_apply, raw_apply]
  let f (b : β) := if ((K.pad s).forward (j,b)).1 = i then (K.pad s).amp (j,b) else 0
  have hs : (∑ b ∈ Finset.univ.map s.pack, f b) = ∑ b, f b := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro b _ hb
    have hne : s.pack (s.read b) ≠ b := fun he =>
      hb (Finset.mem_map.mpr ⟨_, Finset.mem_univ _, he⟩)
    simp [f, pad, hne]
  rw [← hs, Finset.sum_map]
  simp [f, pad, s.read_pack]

theorem matrix_pad (s : Slots α β) :
    (K.pad s).matrix = (Fintype.card β : ℝ)⁻¹ • K.raw := by rw [matrix, raw_pad]

variable {n P : ℕ}

def binary (e : α ≃ Fin n) (hn : 0 < n) (h : n ≤ P) : Channel ι (Fin P) :=
  (select (fun _ : Fin (P/n) => K)).pad (Slots.repeated e hn h)

theorem raw_binary (e : α ≃ Fin n) (hn : 0 < n) (h : n ≤ P) :
    (K.binary e hn h).raw = ((P/n : ℕ) : ℝ) • K.raw := by
  rw [binary, raw_pad, raw_select, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    Nat.cast_smul_eq_nsmul ℝ]

theorem binary_scalar (e : α ≃ Fin n) (hn : 0 < n) (h : n ≤ P) :
    (K.binary e hn h).matrix =
      ((((P/n : ℕ) : ℝ) * n)/P) • K.matrix := by
  have hn' : (n:ℝ) ≠ 0 := by positivity
  have he : Fintype.card α = n := (Fintype.card_congr e).trans (Fintype.card_fin _)
  rw [matrix, raw_binary, matrix, he, Fintype.card_fin, smul_smul, smul_smul]
  congr 1
  field_simp

/-- A wider register doubles the nominal scale. Excess mass is removed by
a single scalar comparison at the end of the path. -/
def balanced (e : α ≃ Fin n) (hn : 0 < n) (h : n ≤ P) : Channel ι (Fin P) :=
  let t : ℝ := P / (2 * (((P/n : ℕ) : ℝ)*n))
  (K.binary e hn h).scale t (by
    have hc := Slots.copies_pos hn h
    rw [Complex.norm_real, Real.norm_of_nonneg (by unfold t; positivity)]
    apply (div_le_one (by positivity)).mpr
    exact_mod_cast Slots.copies_half hn h)

theorem matrix_balanced (e : α ≃ Fin n) (hn : 0 < n) (h : n ≤ P) :
    (K.balanced e hn h).matrix = ((1:ℝ)/2) • K.matrix := by
  have hc := Slots.copies_pos hn h
  have hp := hn.trans_le h
  have hs (c : ℝ) (X : Matrix ι ι ℂ) : (c:ℂ) • X = c • X := by ext; simp [Complex.real_smul]
  unfold balanced
  rw [matrix_scale, hs, binary_scalar, smul_smul]
  congr 1
  field_simp

end Channel
end CoulombDynamics.Leaf
