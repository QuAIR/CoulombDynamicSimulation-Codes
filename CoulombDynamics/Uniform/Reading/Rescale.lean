module

public import CoulombDynamics.Uniform.Reading.Horizon

/-!
# Integer formulas for all scalar queries to the common representative
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Uniform.Reading

open Model CoulombDynamics.Frame

variable {n m b C L : ℕ} {x : Reading}

def convert (b k v : ℕ) : ℤ := ((v*2^k / 2^b:ℕ):ℤ)

theorem convert_eq (b k v : ℕ) :
    convert b k v = floorCode k (gridValue b v) := by
  rw [convert,Int.natCast_ediv,floorCode,gridValue,div_mul_eq_mul_div]
  have he : ((v:ℤ):ℝ)*2^k = (((v*2^k:ℕ):ℤ):ℝ) := by push_cast; rfl
  have hu : (2:ℝ)^b = ((2^b:ℕ):ℝ) := by push_cast; rfl
  rw [he,hu,Int.floor_div_natCast,Int.floor_intCast]

def residue (z : ℤ) (d : ℕ) : ℕ := (z.toNat+d-(-z).toNat%d)%d

theorem residue_eq (z : ℤ) (d : ℕ) (hd : 0 < d) :
    (residue z d : ℤ) = z % d := by
  have hl := Nat.mod_lt (-z).toNat hd
  have he : z = (z.toNat:ℤ) - (-z).toNat := by omega
  rw [residue,Int.natCast_emod,Int.natCast_sub (by omega),Int.natCast_add,Int.natCast_emod]
  have add_d (a : ℤ) : (a+d) % d = a % d := by
    simp
  conv_rhs => rw [he]
  rw [Int.sub_emod,add_d,Int.emod_emod,← Int.sub_emod]

theorem fractional (b : ℕ) (z : ℤ) :
    Int.fract (gridValue b z) = gridValue b (residue z (2^b)) := by
  have he : (2:ℝ)^b = ((2^b:ℕ):ℝ) := by push_cast; rfl
  have hp : 0 < (2^b:ℕ) := by positivity
  rw [gridValue,Int.fract,gridValue,residue_eq _ _ hp,he,Int.floor_div_natCast,
    Int.floor_intCast]
  have e := congrArg (fun a : ℤ => (a:ℝ)) (Int.emod_add_mul_ediv z (↑(2^b:ℕ)))
  simp only [Int.cast_add,Int.cast_mul,Int.cast_natCast] at e
  field_simp
  linarith

theorem time_grid (x : Reading) (b : ℕ) :
    x.time b = gridValue b ((x.clock.toNat-1:ℕ):ℤ) := by
  rw [time,gridValue,unitError,← sub_div,gridValue]
  have hz : ((x.clock.toNat-1:ℕ):ℤ) = max 0 (x.clock-1) := by omega
  rw [hz,Int.cast_max,Int.cast_zero,Int.cast_sub,Int.cast_one,
    ← max_div_div_right (by positivity : 0 ≤ (2:ℝ)^b),zero_div]

theorem horizon_grid (x : Reading) (b : ℕ) :
    x.horizon b = gridValue b ((x.clock.toNat-1+2^b:ℕ):ℤ) := by
  rw [horizon,time_grid,gridValue,gridValue,Int.natCast_add,Int.cast_add]
  push_cast
  field_simp

theorem side_grid (x : Reading) (b : ℕ) :
    (x.model b).side = gridValue b ((max (2^b) x.box.toNat : ℕ) : ℤ) := by
  have h : ((max (2^b) x.box.toNat : ℕ) : ℤ) = max (↑(2^b:ℕ)) x.box := by
    have : 0 < (2^b:ℕ) := by positivity
    omega
  change max 1 (gridValue b x.box) = _
  rw [h,gridValue,gridValue,Int.cast_max,Int.cast_natCast,Nat.cast_pow,Nat.cast_ofNat,
    ← max_div_div_right (by positivity : 0 ≤ (2:ℝ)^b),div_self (by positivity)]

theorem charge_grid (x : Reading) (b : ℕ) (i : Fin x.count) :
    (x.model b).charge i = gridValue b (((x.weight i).toNat+1 : ℕ) : ℤ) := by
  have h : (((x.weight i).toNat+1 : ℕ) : ℤ) = max 1 (x.weight i + 1) := by omega
  change max (unitError b) (gridValue b (x.weight i) + unitError b) = _
  rw [h,unitError,gridValue,gridValue,← add_div,Int.cast_max,Int.cast_add,Int.cast_one,
    ← max_div_div_right (by positivity : 0 ≤ (2:ℝ)^b)]

theorem box_grid (x : Reading) (b k : ℕ) :
    min (x.model b).side ((2:ℝ)^k) =
    gridValue b ((min (max (2^b) x.box.toNat) (2^b*2^k) : ℕ) : ℤ) := by
  rw [side_grid,gridValue,gridValue,Int.cast_natCast,Int.cast_natCast,Nat.cast_min,
    ← min_div_div_right (by positivity : 0 ≤ (2:ℝ)^b)]
  push_cast
  rw [mul_div_cancel_left₀ _ (by positivity)]

theorem tolerance_grid (L : ℕ) : tolerance L = gridValue (L+4) ((1:ℕ):ℤ) := by
  simp [tolerance,unitError,gridValue]

end CoulombDynamics.Uniform.Reading
