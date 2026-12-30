module

public import CoulombDynamics.Uniform.Stream.ClockProduct
public import CoulombDynamics.Model.Bounds
public import CoulombDynamics.Model.Precision

/-!
# Finite delay keys for the laboratory call

A second time query is rounded down so the cost at the key never
exceeds the cost at the true gap. A uniform Hamiltonian bound charges
the resulting error to the spare quarter of the laboratory tolerance.
The accumulator still uses the original, independently rounded query.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Uniform.Clock

open Model CoulombDynamics.Frame
open scoped Matrix.Norms.L2Operator

variable {n m g L C : ℕ} {P : Parameters} {T h δ : ℝ}

def fine (C L : ℕ) := L+L+L+L+C+12

def keyBits (C L : ℕ) := L+fine C L+2

abbrev Key (C L : ℕ) := Fin (2^keyBits C L)

def toKey (C L : ℕ) (z : ℤ) : Key C L :=
  ⟨(z.toNat-1) % 2^keyBits C L,Nat.mod_lt _ (Nat.two_pow_pos _)⟩

def instant (i : Key C L) := gridValue (fine C L) i.val

theorem instant_nonnegative (i : Key C L) : 0 ≤ instant i := by
  unfold instant gridValue
  positivity

theorem key_exact (v : DyadicSample (fine C L) h) (hh : 0 ≤ h) (hu : h ≤ (2:ℝ)^L) :
    instant (toKey C L v.code) = v.down ∧ v.code.natAbs < 2^keyBits C L := by
  have hs : v.code.natAbs < 2^keyBits C L :=
    (sample_code_bound v ((abs_of_nonneg hh).le.trans hu)).trans_lt
      (Nat.pow_lt_pow_right (by decide) (by unfold keyBits; omega))
  refine ⟨?_,hs⟩
  have hcode : ((toKey C L v.code).val:ℤ) = max 0 (v.code-1) := by
    simp only [toKey,Nat.mod_eq_of_lt (show v.code.toNat-1 < 2^keyBits C L by omega)]
    omega
  rw [instant,hcode,v.down_code]

theorem speed (g : ℕ) (ha : P.Admissible n C) (hn : (n:ℝ) ≤ 2^L) (hm : (m:ℝ) ≤ 2^L) :
    ‖(H P : Op n m g)‖ ≤ 2^(L+L+L+C+8) := by
  have ht := ha.2
  have ht' := P.total_nonneg
  have hp : Real.pi^2 ≤ 16 := by nlinarith [Real.pi_lt_four,Real.pi_pos]
  have hv : P.cutoff m ≤ (2:ℝ)^L :=
    (div_le_self (Nat.cast_nonneg m) P.side_ge).trans hm
  have hu := P.cutoff_nonneg m
  have hC : C+1 ≤ (2:ℝ)^C := by exact_mod_cast (Nat.lt_two_pow_self (n:=C))
  apply (norm_H P).trans
  calc
    _ ≤ 6*16*2^L*((2:ℝ)^L)^2 + 52*2^L*(2^L+C*2^L)*2^L := by
      have h : P.total ≤ (C:ℝ)*2^L := ht.trans (by gcongr)
      gcongr
    _ = (148+52*(C:ℝ))*((2:ℝ)^L)^3 := by ring
    _ ≤ (256*(2:ℝ)^C)*((2:ℝ)^L)^3 := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      linarith [(Nat.cast_nonneg C : (0:ℝ) ≤ C)]
    _ = _ := by rw [pow_add,pow_add,pow_add,pow_add]; ring

theorem fine_margin (C L : ℕ) :
    2*unitError (fine C L) * (2:ℝ)^(L+L+L+C+8) ≤ unitError L / 4 := by
  rw [unitError,unitError,show fine C L = L+(L+L+L+C+8)+4 by unfold fine; omega,
    pow_add,pow_add (2:ℝ) L]
  field_simp
  norm_num

theorem rephase (g : ℕ) (ha : P.Admissible n C) (hn : 1 ≤ n) (hm : 1 ≤ m)
    (ht : 0 ≤ T) (hh : 0 ≤ h) (hu : h ≤ T) (hd : 0 < δ) (hd' : δ ≤ 1)
    (hL : budgetLog n m T δ ≤ L) (v : DyadicSample (fine C L) h) :
    let τ := instant (toKey C L v.code)
    τ ≤ h ∧ ‖(lab P τ : Op n m g) - lab P h‖ ≤ δ/4 := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := scale_bounds hn hm ht hd hd'
  have hw := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hL
  have hs := speed g ha (h₁.trans hw) (h₂.trans hw)
  have ht' : h ≤ (2:ℝ)^L := hu.trans ((by linarith : T ≤ 1+T).trans (h₃.trans hw))
  have he : unitError L ≤ δ := by
    rw [unitError,div_le_iff₀ (by positivity),mul_comm]
    exact (div_le_iff₀ hd).mp (h₄.trans hw)
  dsimp only
  rw [(key_exact v hh ht').1]
  refine ⟨v.le hh,(norm_lab_sub P v.down h).trans ?_⟩
  rw [abs_sub_comm]
  exact (mul_le_mul (v.abs_error hh) hs (norm_nonneg _) (by unfold unitError; positivity)).trans
    ((fine_margin C L).trans (by linarith))

end CoulombDynamics.Uniform.Clock
