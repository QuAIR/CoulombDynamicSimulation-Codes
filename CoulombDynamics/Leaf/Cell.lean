module

public import CoulombDynamics.Leaf.TapeSheet

/-!
# Fixed-width words for the arithmetic tapes

Each instruction uses three opcode bits, one sign bit and one
unsigned argument. The same format serves the timer, the initial
registers, the script and the final output tests.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf.Expr

open Matrix
open scoped Matrix.Norms.L2Operator

structure Cell where
  op : Fin 8
  negative : Bool
  magnitude : ℕ

namespace Cell

variable {n k : ℕ}

def emit : Token (Fin n) → Cell
  | .input i => ⟨0,false,i.val⟩
  | .literal z => ⟨1,decide (z < 0),z.natAbs⟩
  | .negative => ⟨2,false,0⟩
  | .root => ⟨3,false,0⟩
  | .plus => ⟨4,false,0⟩
  | .times => ⟨5,false,0⟩
  | .quotient => ⟨6,false,0⟩
  | .select => ⟨7,false,0⟩

def read (n : ℕ) (c : Cell) : Token (Fin n) :=
  match c.op with
  | 0 => if h : c.magnitude < n then .input ⟨c.magnitude,h⟩ else .literal 0
  | 1 => .literal (if c.negative then -(c.magnitude:ℤ) else (c.magnitude:ℤ))
  | 2 => .negative
  | 3 => .root
  | 4 => .plus
  | 5 => .times
  | 6 => .quotient
  | 7 => .select

@[simp] theorem read_emit (a : Token (Fin n)) : read n (emit a) = a := by
  cases a with
  | input i => simp [emit,read]
  | literal z =>
    simp only [emit,read,decide_eq_true_eq]
    congr 1
    split <;> omega
  | _ => rfl

def Fits (v : ℕ) (c : Cell) := c.magnitude < 2^v

theorem fits_emit (c : TapeCode n k) {a : Token (Fin n)} (ha : a ∈ c.code) :
    (emit a).Fits (n+k) := by
  unfold Fits
  cases a with
  | input i =>
    exact i.isLt.trans ((Nat.lt_two_pow_self).trans_le
      (Nat.pow_le_pow_right (by decide) (Nat.le_add_right n k)))
  | literal z => exact (c.literal ha).trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_add_left k n))
  | _ => exact Nat.pow_pos (by decide)

end Cell

namespace TapeCode
variable {n k : ℕ}

def words (c : TapeCode n k) : List Cell := c.code.map Cell.emit

def ofWords (n k : ℕ) (z : List Cell) : TapeCode n k :=
  let xs := z.map (Cell.read n)
  if h : price xs ≤ k then ⟨xs,h⟩ else ⟨[],Nat.zero_le _⟩

@[simp] theorem ofWords_words (c : TapeCode n k) : ofWords n k c.words = c := by
  simp [ofWords,words,List.map_map,Function.comp_def,c.budget]

theorem bounded (c : TapeCode n k) :
    c.words.length ≤ k ∧ ∀ z ∈ c.words, z.Fits (n+k) := by
  refine ⟨by simpa only [words,List.length_map] using c.length,?_⟩
  intro z hz
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
  exact Cell.fits_emit c ha

end TapeCode

structure Page (m : ℕ) where
  rows : List (List Cell)
  count : rows.length = m

namespace Sheet
variable {n m k : ℕ}

def emit (s : Sheet n m k) : Page m :=
  ⟨s.rows.map TapeCode.words, by rw [List.length_map,s.count]⟩

def decode (n k : ℕ) (z : Page m) : Sheet n m k :=
  ⟨z.rows.map (TapeCode.ofWords n k), by rw [List.length_map,z.count]⟩

@[simp] theorem decode_emit (s : Sheet n m k) : decode n k s.emit = s := by
  simp [decode,emit,List.map_map,Function.comp_def]

theorem bounded (s : Sheet n m k) (r : List Cell) (hr : r ∈ s.emit.rows) :
    r.length ≤ k ∧ ∀ z ∈ r, z.Fits (n+k) := by
  obtain ⟨c,_,rfl⟩ := List.mem_map.mp hr
  exact c.bounded

end Sheet
end CoulombDynamics.Leaf.Expr
