module

public import CoulombDynamics.Endpoints.Rate
public import CoulombDynamics.Leaf.Affine

/-!
# Exact rational endpoints without an iteration over the time grid
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.FinalTime

open Model Execution CoulombDynamics.Frame CoulombDynamics.Uniform

open Leaf

variable {t : ℝ} {k r w u i : ℕ}

def spacing (k : ℕ) (t : ℝ) := t / subdivisions k t

theorem spacing_nonneg (k : ℕ) (ht : 0 ≤ t) : 0 ≤ spacing k t := by
  unfold spacing
  positivity

theorem spacing_total (k : ℕ) (t : ℝ) : subdivisions k t * spacing k t = t := by
  rw [spacing, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (subdivisions_pos _ _).ne')]

theorem spacing_short (hk : 0 < k) (t : ℝ) : spacing k t ≤ 1 := by
  exact (subdivisions_below hk t).trans (div_le_self (by norm_num) (by exact_mod_cast hk))

theorem part_interval (hk : 0 < k) (ht : 0 ≤ t) (hi : i < subdivisions k t) :
    Interval t (i*spacing k t) (spacing k t) := by
  have h := spacing_nonneg k ht
  refine ⟨by positivity,h,?_,spacing_short hk _⟩
  conv_rhs => rw [← spacing_total k t]
  simpa only [add_mul,one_mul] using
    mul_le_mul_of_nonneg_right (by exact_mod_cast hi : (i:ℝ)+1 ≤ subdivisions k t) h

theorem subdivisions_binary (ht : 0 ≤ t) (hb : Height w t) (hk : k ≤ 2^u) :
    subdivisions k t ≤ 2^(u+w+2) := by
  have h₁ : t ≤ 2^w := (le_abs_self _).trans hb.bound
  have h₂ : (k:ℝ) ≤ 2^u := by exact_mod_cast hk
  have h : (subdivisions k t : ℝ) ≤ 2^(u+w+2) := by
    refine (subdivisions_le ht).trans ?_
    have hc : k*t ≤ 2^(u+w : ℕ) := by rw [pow_add]; gcongr
    rw [pow_add]
    linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=u+w)]
  exact_mod_cast h

theorem height_spacing (ht : 0 ≤ t) (hb : Height w t) (hk : k ≤ 2^u) :
    Height (w+(u+w+2)) (spacing k t) :=
  hb.div (.of_nat _ (subdivisions_binary ht hb hk))

theorem height_endpoint (ht : 0 ≤ t) (hb : Height w t) (hk : k ≤ 2^u)
    (hi : i ≤ subdivisions k t) :
    Height (u+w+2+(w+(u+w+2))) (i*spacing k t) :=
  (Height.of_nat _ (hi.trans (subdivisions_binary ht hb hk))).mul (height_spacing ht hb hk)

theorem subdivisions_exact (a d : ℕ) (hd : 0 < d) (k : ℕ) :
    subdivisions k (a/(d:ℝ)) = (k*a+d-1)/d+1 := by
  rw [subdivisions, ← mul_div_assoc,← Nat.cast_mul]
  congr 1
  apply le_antisymm
  · rw [Nat.ceil_le,div_le_iff₀ (by positivity : (0:ℝ)<d)]
    have he := Nat.mod_lt (k*a+d-1) hd
    have hh := Nat.mod_add_div (k*a+d-1) d
    rw [Nat.mul_comm d] at hh
    exact_mod_cast (show k*a ≤ (k*a+d-1)/d*d by omega)
  · have he := Nat.le_ceil ((k*a:ℕ) / (d:ℝ))
    rw [div_le_iff₀ (by positivity : (0:ℝ)<d)] at he
    let c := ⌈((k*a:ℕ) / (d:ℝ))⌉₊
    have hi : k*a ≤ c*d := by exact_mod_cast he
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul hd).mpr
    change k*a+d-1 < (c+1)*d
    rw [Nat.succ_mul]
    omega

end CoulombDynamics.FinalTime
