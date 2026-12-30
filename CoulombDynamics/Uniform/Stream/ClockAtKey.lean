module

public import CoulombDynamics.Uniform.Stream.ClockRead

/-!
# Answering the laboratory clock queries at a finite delay

Only the time port changes. A query at precision b is answered by
one multiplication and one unsigned division, even when b exceeds
the precision of the key. The box, charge and position ports simply
forward the original request.
-/

@[expose] public section
namespace CoulombDynamics.Uniform.Clock

open Model Machine CoulombDynamics.Frame

variable {C L : ℕ} {P : Parameters} {T : ℝ}

def scaleTime : Reg → Expr Reg
  | .prev => .binary .div (.binary .mul (.get .prev) (.get .gap)) (.get .half)
  | j => .get j

def keyCode (i : Key C L) (b : ℕ) : ℤ :=
  tick scaleTime (width scaleTime (keyBits C L+b))
    (args (fine C L) i.val (2^b)) .prev

theorem keyCode_eq (i : Key C L) (b : ℕ) :
    keyCode i b = ((i.val * 2^b / 2^fine C L : ℕ) : ℤ) := by
  have h : ∀ j, args (fine C L) i.val (2^b) j ≤ 2^(keyBits C L+b) := by
    intro j
    cases j with
    | prev => exact i.isLt.le.trans (Nat.pow_le_pow_right (by decide) (by omega))
    | gap => exact Nat.pow_le_pow_right (by decide) (by omega)
    | half => exact Nat.pow_le_pow_right (by decide) (by unfold keyBits; omega)
  rw [keyCode,tick_eq _ h]
  rfl

theorem keyCode_floor (i : Key C L) (b : ℕ) :
    keyCode i b = floorCode b (instant i) := by
  rw [keyCode_eq,Int.natCast_ediv,instant,floorCode,gridValue,div_mul_eq_mul_div]
  have he : ((i.val:ℤ):ℝ)*2^b = (((i.val*2^b:ℕ):ℤ):ℝ) := by push_cast; rfl
  have hu : (2:ℝ)^fine C L = ((2^fine C L:ℕ):ℝ) := by push_cast; rfl
  rw [he,hu,Int.floor_div_natCast,Int.floor_intCast]

theorem keyCode_cost (C L b : ℕ) :
    instructions scaleTime 1 ≤ factor scaleTime ∧
    storage scaleTime (keyBits C L+b) ≤ factor scaleTime * (5*L+C+b+15) := by
  simpa only [mul_one,show keyBits C L+b+1 = 5*L+C+b+15 by unfold keyBits fine; omega] using
    Machine.costs scaleTime 1 (keyBits C L+b)

def atKey (s : Supply P T) (i : Key C L) : Supply P (instant i) where
  box := s.box
  time b := ⟨keyCode i b,by rw [keyCode_floor]; exact (DyadicSample.ofFloor b (instant i)).close⟩
  weight := s.weight
  coordinate := s.coordinate

theorem time_atKey (s : Supply P T) (i : Key C L) (b : ℕ) :
    (atKey s i).time b = DyadicSample.ofFloor b (instant i) := by
  suffices ∀ x y : DyadicSample b (instant i), x.code = y.code → x = y from
    this _ _ (keyCode_floor i b)
  rintro ⟨x,hx⟩ ⟨y,hy⟩ (rfl : x = y)
  rfl

theorem sample_atKey (s : Supply P T) (i : Key C L) (b : ℕ) :
    ((atKey s i).sample b).time.code = keyCode i b ∧
    ((atKey s i).sample b).inverse = (s.sample b).inverse ∧
    ((atKey s i).sample b).prefactor = (s.sample b).prefactor ∧
    ((atKey s i).sample b).coarse = (s.sample b).coarse ∧
    ((atKey s i).sample b).charge = (s.sample b).charge ∧
    ((atKey s i).sample b).position = (s.sample b).position :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

end CoulombDynamics.Uniform.Clock
