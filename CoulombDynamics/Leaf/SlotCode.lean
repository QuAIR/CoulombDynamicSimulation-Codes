module

public import CoulombDynamics.Leaf.SlotFields

/-!
# Integer circuits for full and narrow transfer slots

Coordinates are little-endian. The narrow format uses the first
maximal outgoing axis, its sign, the transverse digits and the
integer offset below the upper root.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Frame CoulombDynamics.Model
open XYZ

namespace SlotFields

variable {I : Type}

def narrowDecode (r : Natural I) (B : Fraction I) (u : Vec I) (i : Natural I) : Vec I :=
  let a := axis r B i
  let v := transverse r B i
  let z := upper u B a v - (side r B i % block r B % offset r B)
  insertAxis a (half (signOffset r B i z - pick a u)) v

def decode (nw : Condition I) (r : Natural I) (B : Fraction I) (u : Vec I)
    (i : Natural I) : Vec I :=
  fun k => nw.int (narrowDecode r B u i k) (coordinates r i 3 k)

def pack (r : Natural I) (x : Expr I) : Natural I := Natural.ofTerm (x+2*r.term)

def packTwo (r : Natural I) (v : Vec I 2) :=
  pack r (v 0) + pack r (v 1) * (4*r)

def packThree (r : Natural I) (v : Vec I) :=
  pack r (v 0) + pack r (v 1) * (4*r) + pack r (v 2) * (4*r)^2

def narrowEncode (r : Natural I) (B : Fraction I) (u v : Vec I) :=
  let x := out u v
  let a := XYZ.axis x
  let t := omitAxis a v
  let off := upper u B a t - Natural.abs (pick a x)
  off + offset r B * packTwo r t +
    block r B * (Condition.le 0 (pick a x)).nat 1 0 + 2*block r B*a

def encode (nw : Condition I) (r : Natural I) (B : Fraction I) (u v : Vec I) :=
  nw.nat (narrowEncode r B u v) (packThree r v)

variable (ρ : I → ℤ) (r : Natural I) (B : Fraction I) (i : Natural I) (u v : Vec I)

theorem sign_value (z : Natural I) :
    Expr.eval ρ (signOffset r B i z) =
      if SlotMath.sideIndex (r.value ρ) (B.value ρ) (i.value ρ) /
        SlotMath.blockSize (r.value ρ) (B.value ρ) = 1
      then (z.value ρ : ℤ) else -(z.value ρ:ℤ) := by
  simp [signOffset]

theorem narrowDecode_value :
    XYZ.read ρ (narrowDecode r B u i) =
      SlotMath.decodeNarrow (r.value ρ) (B.value ρ) (XYZ.read ρ u) (i.value ρ) := by
  have ha := axis_value ρ r B i
  simp only [narrowDecode,insert_value ρ ha,half_value,Expr.eval_sub,sign_value,pick_value ρ ha,
    Natural.value_sub,upper_value ρ B _ ha,transverse_value,Natural.value_mod,side_value,
    block_value,offset_value,SlotMath.decodeNarrow]
  rfl

theorem decode_value (nw : Condition I) :
    XYZ.read ρ (decode nw r B u i) =
      SlotMath.decode (decide (nw.holds ρ)) (r.value ρ) (B.value ρ) (XYZ.read ρ u) (i.value ρ) := by
  by_cases h : nw.holds ρ
  · rw [SlotMath.decode,decide_eq_true h,ite_eq_left rfl,← narrowDecode_value]
    funext k
    simp [XYZ.read,decode,h]
  · rw [SlotMath.decode,decide_eq_false h,ite_eq_right Bool.false_ne_true]
    have he := coordinates_value ρ r i 3
    funext k
    simpa [XYZ.read,decode,h,SlotMath.decodeFull] using congrFun he k

theorem pack_value (x : Expr I) :
    (pack r x).value ρ = (Expr.eval ρ x + 2*(r.value ρ:ℤ)).toNat := by
  simp [pack]

theorem packTwo_value (v : Vec I 2) :
    (packTwo r v).value ρ = SlotMath.encodeAxis (r.value ρ) (XYZ.read ρ v) := by
  simp [packTwo,pack_value,SlotMath.encodeAxis,Fin.sum_univ_two,XYZ.read]

theorem packThree_value :
    (packThree r v).value ρ = SlotMath.encodeAxis (r.value ρ) (XYZ.read ρ v) := by
  simp [packThree,pack_value,SlotMath.encodeAxis,Fin.sum_univ_three,XYZ.read]

theorem narrowEncode_value :
    (narrowEncode r B u v).value ρ =
      SlotMath.encodeNarrow (r.value ρ) (B.value ρ) (XYZ.read ρ u) (XYZ.read ρ v) := by
  have ha := XYZ.axis_value ρ (out u v)
  simp only [narrowEncode,Natural.value_add,Natural.value_mul,Natural.value_sub,
    upper_value ρ B _ ha,packTwo_value,omit_value ρ ha,Condition.value_nat,Condition.holds_le,
    Expr.eval_zero,Natural.value_0,Natural.value_1,Natural.value_2,block_value,offset_value,
    Natural.value_abs,pick_value ρ ha,ha,read_out,SlotMath.encodeNarrow]
  simp only [← show ∀ i, XYZ.read ρ (out u v) i = Expr.eval ρ (out u v i) from fun _ => rfl,read_out]

theorem encode_value (nw : Condition I) :
    (encode nw r B u v).value ρ =
      SlotMath.encode (decide (nw.holds ρ)) (r.value ρ) (B.value ρ) (XYZ.read ρ u) (XYZ.read ρ v) := by
  simp [encode,narrowEncode_value,packThree_value,SlotMath.encode]

end SlotFields
end CoulombDynamics.Leaf
