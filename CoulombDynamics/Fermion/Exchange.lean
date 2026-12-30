module

public import CoulombDynamics.Fermion.Direct

/-!
# Exchange suppression by spacing the occupied packets

The relevant exchange transfers must be close to the difference
of the two cube origins. There are at most `(2*W+1)^3` of them and
every one is large. No rapidly oscillatory cancellation is required.
-/

@[expose] public section

noncomputable section

open Finset
open CoulombDynamics.Model (Parameters Record Lattice weight idx)
open CoulombDynamics.Frame (cube boxRadius)

namespace CoulombDynamics.Fermion

variable {m g M W r : ℕ} {p : Parameters} {o u w v : Lattice} {s : Fin g} {t h : ℝ}

/-- Separation between distinct occupied cubes, in units of their width. -/
def pitch : ℕ := 65536

def Apart (W : ℕ) (o w : Lattice) : Prop :=
  ∃ i, o i + (pitch : ℤ) * W ≤ w i ∨ w i + (pitch : ℤ) * W ≤ o i

theorem exchange_large {x : Record m g → ℂ}
    (hn : exchangePart p t x (packet (box m s w W)) (packet (box m s u W)) v ≠ 0) :
    v - (w - u) ∈ cube W := by
  have h : transferElement p t v (packet (box m s w W)) (packet (box m s u W)) ≠ 0 := by
    intro hz
    exact hn (by rw [exchangePart, hz, zero_mul, Complex.zero_re, mul_zero])
  obtain ⟨a, b, ha, hb, _, he⟩ := transfer_nonzero h
  rw [Frame.mem_cube, Frame.boxRadius_le_iff]
  intro i
  have h₁ := (mem_box.mp (packet_mem ha)).2 i
  have h₂ := (mem_box.mp (packet_mem hb)).2 i
  rw [he, Pi.add_apply] at h₁
  simp only [Pi.sub_apply]
  omega

theorem exchange_radius (hw : Apart W o w) (hv : v - (w - adjacent o W) ∈ cube W) :
    65534 * W ≤ boxRadius v := by
  obtain ⟨i, hi⟩ := hw
  have h₀ := Frame.natAbs_le_boxRadius v i
  have h₁ := Frame.boxRadius_le_iff.mp (Frame.mem_cube.mp hv) i
  simp only [pitch, Nat.cast_ofNat] at hi
  simp only [Pi.sub_apply, adjacent] at h₁
  split at h₁ <;> omega

theorem exchange_le_weight (p : Parameters) (t : ℝ)
    {x y z : Record m g → ℂ} (hx : mass x = 1) (hy : mass y = 1) (hz : mass z = 1)
    (v : Lattice) : exchangePart p t x y z v ≤ weight p v := by
  apply mul_le_of_le_one_right (Frame.weight_nonneg p v)
  refine (Complex.re_le_norm _).trans ?_
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (transfer_norm _ _ _ hy hz)).trans
    (transfer_norm _ _ _ hx hy)

theorem exchange_count_bound {f : Lattice → ℝ} (p : Parameters) (m : ℕ)
    (hw : Apart W o w) (hW : 0 < W) (hle : ∀ v, f v ≤ weight p v)
    (hs : ∀ v, f v ≠ 0 → v - (w - adjacent o W) ∈ cube W) :
    ∑ v ∈ cube m, f v ≤ (W : ℝ) / p.side / 4194304 := by
  have hp := p.side_pos
  let S := (cube m).filter fun v => f v ≠ 0
  have hS : S.card ≤ (3 * W) ^ 3 := by
    refine le_trans (b := (cube W).card) ?_ ?_
    · exact card_le_card_of_injOn (fun v => v - (w - adjacent o W))
        (fun v hv => hs v (mem_filter.mp hv).2) (fun _ _ _ _ h => sub_left_inj.mp h)
    rw [Frame.cube_card]
    exact Nat.pow_le_pow_left (by omega) _
  rw [← Finset.sum_filter_of_ne (p := fun v => f v ≠ 0) (fun _ _ e => e)]
  change ∑ v ∈ S, f v ≤ _
  calc
    _ ≤ ∑ _v ∈ S, 1 / (p.side * ((65534 * W : ℕ) : ℝ)^2) := by
      refine Finset.sum_le_sum fun v hv => (hle v).trans ?_
      exact Frame.weight_le_radius p (by omega) (exchange_radius hw (hs v (mem_filter.mp hv).2))
    _ ≤ (((3 * W) ^ 3 : ℕ) : ℝ) * (1 / (p.side * ((65534 * W : ℕ) : ℝ)^2)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      gcongr
    _ ≤ _ := by
      push_cast
      field_simp
      norm_num

theorem packet_mass {o : Lattice} (ho : Inside m W o) (s : Fin g) (hW : 0 < W) :
    mass (packet (box m s o W)) = 1 :=
  mass_of_pair (packet_pair _ (by rw [ho.card]; positivity))

theorem collision_lower (ho : Inside M (4*r) o)
    (hu : Inside M (4*r) (adjacent o (4*r))) (hw : Inside M (4*r) w)
    (hm : M ≤ m) (hr : 0 < r) (ht : 0 ≤ t) (hth : t ≤ h)
    (hsmall : 384 * M * ((4*r : ℕ) : ℝ) * h / p.side ^ 2 ≤ 1) (s : Fin g)
    (ha : Apart (4*r) o w) :
    ((4*r : ℕ) : ℝ) / p.side / 4194304 ≤
      (collision p t (packet (box m s o (4*r))) (packet (box m s w (4*r)))
        (packet (box m s (adjacent o (4*r)) (4*r)))).re := by
  have hW : 0 < 4 * r := by positivity
  have h₁ := direct_sum_lower ho hu hw hm hr ht hth hsmall s
  have h₂ := exchange_count_bound p (2*m) ha hW (exchange_le_weight p t
    (packet_mass (ho.mono hm) s hW) (packet_mass (hw.mono hm) s hW)
    (packet_mass (hu.mono hm) s hW)) (fun _ h => exchange_large h)
  rw [collision_parts]
  linarith

end CoulombDynamics.Fermion
