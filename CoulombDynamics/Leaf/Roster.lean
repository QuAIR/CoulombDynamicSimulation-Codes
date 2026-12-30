module

public import CoulombDynamics.Leaf.Low

/-!
# Drawing a subset without counting its permutations

A register stores a list of local record numbers. Only strictly
increasing lists are retained, so the sum contains each subset once.
The list order is the physical order inside the current group.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Frame

variable {ι V : Type*} {W v q N f : ℕ}

def activeSum (e : Fin W ↪ V) (f : ℕ) (B : Finset V → Matrix ι ι ℂ) :=
  ∑ s : Finset (Fin W), (f:ℝ)^(s.card-1) • B (s.map e)

def entries (u : Fin v → Fin W) := Finset.univ.image u

theorem entries_card {u : Fin v → Fin W} (hu : StrictMono u) :
    (entries u).card = v := by
  rw [entries, Finset.card_image_of_injective _ hu.injective, Finset.card_univ, Fintype.card_fin]

theorem entries_injective {u w : Fin v → Fin W} (hu : StrictMono u) (hw : StrictMono w)
    (h : entries u = entries w) : u = w := by
  have he := entries_card hu
  have h1 : u = (entries u).orderEmbOfFin he :=
    Finset.orderEmbOfFin_unique he (fun i => Finset.mem_image_of_mem _ (Finset.mem_univ _)) hu
  have h2 : w = (entries u).orderEmbOfFin he := by
    apply Finset.orderEmbOfFin_unique he _ hw
    intro i
    rw [h]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  exact h1.trans h2.symm

open scoped Classical in
theorem entries_sum (v : ℕ) (F : Finset (Fin W) → Matrix ι ι ℂ) :
    (∑ u : Fin v → Fin W, if StrictMono u then F (entries u) else 0) =
      ∑ s ∈ Finset.univ.filter (fun s : Finset (Fin W) => s.card = v), F s := by
  rw [← Finset.sum_filter]
  apply Finset.sum_bij (fun u _ => entries u)
  · intro u hu
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, entries_card (Finset.mem_filter.mp hu).2⟩
  · intro u hu w hw
    exact entries_injective (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hw).2
  · intro s hs
    have he := (Finset.mem_filter.mp hs).2
    exact ⟨s.orderEmbOfFin he,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (s.orderEmbOfFin he).strictMono⟩,
      Finset.image_orderEmbOfFin_univ s he⟩
  · intros; rfl

def level (e : Fin W ↪ V) (f : ℕ) (B : Finset V → Matrix ι ι ℂ) (j : ℕ) :=
  ∑ s ∈ Finset.univ.filter (fun s : Finset (Fin W) => s.card = j+1),
    (f:ℝ)^j • B (s.map e)

theorem levels_eq (e : Fin W ↪ V) (f : ℕ) {B : Finset V → Matrix ι ι ℂ}
    (h : ∀ s, B s ≠ 0 → 1 ≤ s.card ∧ s.card ≤ q+1) :
    ∑ j ∈ Finset.range (q+1), level e f B j = activeSum e f B := by
  unfold level activeSum
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  by_cases hz : B (s.map e) = 0
  · simp [hz]
  have hs := h _ hz
  rw [Finset.card_map] at hs
  rw [Finset.sum_eq_single_of_mem (s.card-1) (Finset.mem_range.mpr (by omega))]
  · rw [ite_eq_left (show s.card = s.card - 1 + 1 by omega)]
  · exact fun j _ hj => ite_eq_right (by omega : s.card ≠ j+1)

theorem level_zero (e : Fin 0 ↪ V) (f : ℕ) (B : Finset V → Matrix ι ι ℂ) (j : ℕ) :
    level e f B j = 0 := by
  unfold level
  apply Finset.sum_eq_zero
  intro s hs
  have hc := (Finset.mem_filter.mp hs).2
  have h := Finset.card_le_univ s
  rw [Fintype.card_fin] at h
  omega

theorem level_scale (hN : 1 ≤ N) (hW : f * W ≤ 8 * N) (j : ℕ) :
    (W:ℝ)^(j+1) * ((f:ℝ)^j * supportCost N (j+1)) ≤ W := by
  have hh : (f:ℝ) * W ≤ 8 * N := by exact_mod_cast hW
  have he : (f:ℝ) * W * reserve N ≤ 1 := by
    rw [reserve, ← mul_div_assoc, mul_one]
    exact (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) N])
  have hp := reserve_pos hN
  calc
    _ = W * ((f:ℝ) * W * reserve N)^j := by
      rw [supportCost, Nat.add_sub_cancel, pow_succ, mul_pow, mul_pow]
      ring
    _ ≤ W * (1:ℝ) := mul_le_mul_of_nonneg_left (pow_le_one₀ (by positivity) he) (by positivity)
    _ = _ := mul_one _

end CoulombDynamics.Leaf
