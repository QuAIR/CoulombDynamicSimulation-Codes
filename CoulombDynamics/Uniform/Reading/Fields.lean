module

public import CoulombDynamics.Uniform.Read
public import CoulombDynamics.Frame.Rounding

/-!
# Canonical dyadic data obtained from one set of integer readings
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Uniform

open Model CoulombDynamics.Frame

/-- After the precision has been selected, each entry is a signed integer.
The source rows can be read on demand in their original order. -/
structure Reading where
  count : ℕ
  box : ℤ
  clock : ℤ
  weight : Fin count → ℤ
  coordinate : Fin count → Fin 3 → ℤ

namespace Reading

variable {n m C b L : ℕ} {p : Parameters} {T ε : ℝ}

def capture (s : Supply p T) (b : ℕ) : Reading where
  count := p.sources
  box := (s.box b).code
  clock := (s.time b).code
  weight i := (s.weight i b).code
  coordinate i j := (s.coordinate i j b).code

def tolerance (L : ℕ) := unitError (L+4)

def digits (C L : ℕ) := roundingBits C (L+4)+6

theorem tolerance_pos (L : ℕ) : 0 < tolerance L := unitError_pos _

theorem tolerance_lt (L : ℕ) : tolerance L < 1/2 := by
  have h : (2:ℝ)^4 ≤ 2^(L+4) := pow_le_pow_right₀ (by norm_num) (by omega)
  unfold tolerance unitError
  exact (one_div_le_one_div_of_le (by norm_num) h).trans_lt (by norm_num)

/-- This is the only model used to generate the common program.
Neither the true parameters nor witnesses of the error promises are
fields of the input. The maximum in each charge protects positivity. -/
def model (x : Reading) (b : ℕ) : Parameters where
  side := max 1 (gridValue b x.box)
  sources := x.count
  charge i := max (unitError b) (gridValue b (x.weight i) + unitError b)
  position i j := gridValue b (x.coordinate i j)
  side_ge := le_max_left _ _
  charge_pos _ := lt_of_lt_of_le (unitError_pos _) (le_max_left _ _)

def time (x : Reading) (b : ℕ) : ℝ :=
  max 0 (gridValue b x.clock - unitError b)

theorem time_nonneg (x : Reading) (b : ℕ) : 0 ≤ x.time b := le_max_left _ _

theorem time_le (s : Supply p T) (ht : 0 ≤ T) (b : ℕ) :
    (capture s b).time b ≤ T := (s.time b).le ht

theorem time_error (s : Supply p T) (ht : 0 ≤ T) (b : ℕ) :
    |T - (capture s b).time b| ≤ 2 * unitError b := (s.time b).abs_error ht

theorem narrow (h : 1 ≤ b) : 2 * unitError b ≤ 1 := by
  have h₁ : (2:ℝ)^1 ≤ 2^b := pow_le_pow_right₀ (by norm_num) h
  rw [unitError, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  linarith

theorem charge_bounds (s : Supply p T) (b : ℕ) (i : Fin p.sources) :
    p.charge i ≤ ((capture s b).model b).charge i ∧
    ((capture s b).model b).charge i - p.charge i ≤ 2*unitError b := by
  obtain ⟨hl,hu⟩ := abs_le.mp (s.weight i b).close
  change p.charge i ≤ max (unitError b) (gridValue b (s.weight i b).code + unitError b) ∧
    max (unitError b) (gridValue b (s.weight i b).code + unitError b) - _ ≤ _
  exact ⟨le_max_of_le_right (by linarith),
    sub_le_iff_le_add.mpr (max_le (by linarith [p.charge_pos i,unitError_pos b])
      (by linarith))⟩

theorem admissible (s : Supply p T) (hb : 1 ≤ b) (ha : p.Admissible n C) :
    ((capture s b).model b).Admissible n (2*C) := by
  constructor
  · change p.sources ≤ _
    rw [mul_assoc]
    exact ha.1.trans (by omega)
  have h : (p.sources:ℝ) ≤ C*(n:ℝ) := by exact_mod_cast ha.1
  have hsum : (∑ i : Fin p.sources, ((capture s b).model b).charge i) ≤
      ∑ i : Fin p.sources, (p.charge i+1) :=
    Finset.sum_le_sum (fun i _ => by linarith [(charge_bounds s b i).2,narrow hb])
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one] at hsum
  have ha' := ha.2
  unfold Parameters.total at ha' ⊢
  push_cast
  exact hsum.trans (by linarith)

def Bounded (n C L b : ℕ) (x : Reading) : Prop :=
  x.count ≤ C*n ∧ x.box.natAbs ≤ 2^(b+1+b) ∧ x.clock.natAbs ≤ 2^(L+1+b) ∧
    (∀ i, (x.weight i).natAbs ≤ 2^(C+L+1+b)) ∧
    ∀ i j, (x.coordinate i j).natAbs ≤ 2^(1+b)

theorem bounded (s : Supply p T) (b : ℕ) (ha : p.Admissible n C)
    (hn : (n:ℝ) ≤ 2^L) (ht : 0 ≤ T) (ht' : T ≤ 2^L) :
    Bounded n C L b (capture s b) :=
  ⟨ha.1,s.box_code b,s.time_code ht ht' b,fun i => s.weight_code ha hn i b,
    fun i j => s.position_code i j b⟩

end Reading

end CoulombDynamics.Uniform
