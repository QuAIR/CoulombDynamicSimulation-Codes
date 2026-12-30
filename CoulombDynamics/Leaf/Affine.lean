module

public import CoulombDynamics.Leaf.RotationSpeed

/-!
# Affine clocks and uniform short segments

Every segment is simulated on the unit time interval with nominal
mass one half. The rejection table then uses exact factorial thresholds
and is shared by all offsets, group sizes and physical clock rates.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Frame CoulombDynamics.Execution

variable {ι α σ : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
  {A L T u δ : ℝ} {F : ℝ → Matrix ι ι ℂ}

structure Family (ι α : Type*) [Fintype ι] [DecidableEq ι] [Fintype α]
    (A L T : ℝ) (F : ℝ → Matrix ι ι ℂ) where
  rate_nonneg : 0 ≤ A
  speed_nonneg : 0 ≤ L
  continuous : Continuous F
  skew : ∀ t, (F t)ᴴ = -F t
  speed : Grid.Speed F T L
  select : ∀ t ∈ Set.Icc 0 T, Scaled ι α A (F t)

def affine (F : ℝ → Matrix ι ι ℂ) (u δ t : ℝ) := δ • F (u+δ*t)

omit [Fintype ι] [DecidableEq ι] in
theorem affine_continuous (hF : Continuous F) (u δ : ℝ) : Continuous (affine F u δ) := by
  unfold affine
  fun_prop

omit [Fintype ι] [DecidableEq ι] in
theorem affine_skew (hF : ∀ t, (F t)ᴴ = -F t) (u δ t : ℝ) :
    (affine F u δ t)ᴴ = -affine F u δ t := by
  simp [affine, hF]

theorem affine_ordered (hF : Continuous F) (hs : ∀ t, (F t)ᴴ = -F t) (u δ : ℝ) :
    ordered (affine F u δ) = fun t => ordered F (u+δ*t) * (ordered F u)ᴴ := by
  apply ordered_unique (affine_continuous hF _ _) (affine_skew hs _ _)
  · intro t
    have hd : HasDerivAt (fun t : ℝ => u+δ*t) δ t := by
      simpa only [mul_one] using ((hasDerivAt_id' t).const_mul δ).const_add u
    have hh := ((ordered_deriv hF (u+δ*t)).scomp t hd).mul_const (ordered F u)ᴴ
    simpa only [Function.comp_def, affine, smul_mul_assoc, mul_assoc] using hh
  · rw [mul_zero, add_zero]
    exact (ordered_unitary hF hs u).2

theorem affine_step (hF : Continuous F) (hs : ∀ t, (F t)ᴴ = -F t) (u δ : ℝ) :
    ordered (affine F u δ) 1 * ordered F u = ordered F (u+δ) := by
  rw [affine_ordered hF hs]
  dsimp only
  rw [mul_one, mul_assoc,
    show (ordered F u)ᴴ * ordered F u = 1 from (ordered_unitary hF hs u).1, mul_one]

structure Interval (T u δ : ℝ) : Prop where
  left : 0 ≤ u
  span : 0 ≤ δ
  right : u + δ ≤ T
  short : δ ≤ 1

theorem Interval.mem (h : Interval T u δ) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    u + δ*t ∈ Set.Icc 0 T :=
  ⟨add_nonneg h.left (mul_nonneg h.span ht.1),
    (add_le_add_right (mul_le_of_le_one_right h.span ht.2) u).trans h.right⟩

theorem Interval.speed (h : Interval T u δ) (hf : Grid.Speed F T L) (hL : 0 ≤ L) :
    Grid.Speed (affine F u δ) 1 L := by
  intro x hx y hy
  rw [affine, affine, ← smul_sub, norm_smul, Real.norm_of_nonneg h.span]
  apply (mul_le_of_le_one_left (norm_nonneg _) h.short).trans
  apply (hf _ (h.mem hx) _ (h.mem hy)).trans
  rw [add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_nonneg h.span]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _) h.short) hL

def Family.retime (P : Family ι α A L T F) (h : Interval T u δ) (ha : δ*A ≤ 1/2) :
    Family ι α (1/2) L 1 (affine F u δ) where
  rate_nonneg := by norm_num
  speed_nonneg := P.speed_nonneg
  continuous := affine_continuous P.continuous _ _
  skew := affine_skew P.skew _ _
  speed := h.speed P.speed P.speed_nonneg
  select t ht := ((P.select _ (h.mem ht)).factor δ).relax
    (mul_nonneg h.span P.rate_nonneg) ha (by norm_num)

theorem unit_mesh_mem {i b : ℕ} (hi : i < 2^b) :
    i * Grid.mesh 1 b ∈ Set.Icc (0:ℝ) 1 := by
  have h : 0 ≤ Grid.mesh 1 b := by unfold Grid.mesh; positivity
  exact ⟨by positivity, (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr hi.le) h).trans_eq (Grid.mesh_total 1 b)⟩

variable [Fintype σ] [DecidableEq σ]

theorem Family.segment {d q b : ℕ} (P : Family ι α (1/2) L 1 F)
    (hL : L ≤ 2^d) (hb : q+4+d ≤ b) (V : ℕ → Counter.Call ι σ) (s₀ : σ)
    (hV : ∀ i, (V i)ᴴ * V i = 1)
    (hB : ∀ i (hi : i < 2^b),
      ‖block s₀ (V i) - (P.select _ (unit_mesh_mem hi)).path.matrix‖ ≤ unitError (q+4)) :
    let E := encode (Grid.start ι s₀ (q+4) b (q+4))
    ‖Grid.segment V s₀ (1/2) 1 (q+4) b (q+4) * E - E * ordered F 1‖ ≤ unitError q := by
  apply Grid.segment_clean V s₀ P.continuous P.skew zero_le_one le_rfl P.rate_nonneg
    (by norm_num) P.speed_nonneg hL P.speed hb hV
  intro i hi
  rw [← (P.select _ (unit_mesh_mem hi)).eval, ← smul_sub, norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (by norm_num)).trans (hB i hi)

end CoulombDynamics.Leaf
