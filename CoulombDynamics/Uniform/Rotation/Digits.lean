module

public import CoulombDynamics.Uniform.Rotation.Turn

/-!
# Two binary integers suffice for each logical rotation
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Uniform.Rotation

open Execution Model Matrix CoulombDynamics.Partition

open Workspace CoulombDynamics.Frame
open scoped Matrix.Norms.L2Operator

def coinOf (a : Axis) : Probability := ⟨a.probability,a.valid⟩

theorem realized (a : Axis) : (coinOf a).axis.op = a.op := by
  ext i j
  exact (a.entries i j).symm

def probability (b : ℕ) (i : Fin (2^b+1)) : Probability where
  val := gridValue b i.val
  property := by
    rw [gridValue]
    refine ⟨by positivity,?_⟩
    rw [div_le_one (by positivity : (0:ℝ) < 2^b)]
    exact_mod_cast Nat.le_of_lt_succ i.isLt

def index (p : Probability) (b : ℕ) : Fin (2^b+1) where
  val := (floorCode b p.val).toNat
  isLt := by
    have h := (rounded_range p b).2
    rw [gridValue,div_le_one (by positivity : (0:ℝ) < 2^b)] at h
    have hh : floorCode b p.val ≤ (2:ℤ)^b := by exact_mod_cast h
    apply Nat.lt_succ_of_le
    rw [Int.toNat_le]
    exact_mod_cast hh

theorem index_val (p : Probability) (b : ℕ) :
    ((index p b).val:ℤ) = floorCode b p.val := by
  have h := (rounded_range p b).1
  rw [gridValue,le_div_iff₀ (by positivity : (0:ℝ) < 2^b),zero_mul] at h
  exact Int.toNat_of_nonneg (by exact_mod_cast h)

theorem index_probability (p : Probability) (b : ℕ) :
    probability (bits b) (index p (bits b)) = rounded p b := by
  have he : ∀ a d : Probability, a.val = d.val → a = d := by
    rintro ⟨x,hx⟩ ⟨y,hy⟩ h
    change x = y at h
    subst y
    rfl
  apply he
  simp only [probability,index_val,rounded]

structure Digits (b : ℕ) where
  mass : Fin (2^bits (b+1)+1)
  turn : Fin (2^(b+4))

variable {b : ℕ}

def Digits.pulse (x : Digits b) : Pulse :=
  ⟨(probability (bits (b+1)) x.mass).axis,angle x.turn⟩

def pack (a : Pulse) (v : Reading b a.angle) : Digits b :=
  ⟨index (coinOf a.axis) (bits (b+1)),ticks (b+4) v.code⟩

theorem pack_error (a : Pulse) (v : Reading b a.angle) :
    ‖(pack a v).pulse.matrix-a.matrix‖ ≤ unitError b := by
  let p := coinOf a.axis
  let u := rounded p (b+1)
  let t := 2*Real.pi*gridValue (b+4) v.code
  have h₁ : ‖u.axis.op-a.axis.op‖ ≤ unitError (b+1) := by
    have h := rounded_error p (b+1)
    rw [Probability.pulse,Probability.pulse,Pulse.reflection_matrix,Pulse.reflection_matrix,
      show p.axis.op = a.axis.op from realized _] at h
    exact h
  have h₂ : (pack a v).pulse.matrix = (Pulse.mk u.axis t).matrix := by
    change _ = u.axis.twist (cis t)
    unfold pack Digits.pulse Pulse.matrix
    simp only [index_probability]
    change u.axis.twist (cis (angle (ticks (b+4) v.code))) = _
    rw [ticks_cis]
  rw [h₂]
  refine (matrix_error _ _).trans ((add_le_add h₁ (phase_error v)).trans_eq ?_)
  rw [unitError,unitError,pow_succ]
  field_simp
  ring

end CoulombDynamics.Uniform.Rotation
