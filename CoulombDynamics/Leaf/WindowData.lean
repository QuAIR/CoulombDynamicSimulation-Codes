module

public import CoulombDynamics.Leaf.Mux
public import CoulombDynamics.Leaf.WindowSpec

/-!
# Interpreting a nonempty interval as one query

The leading header is present even when all rows are padding.
Only its count and multiplicity are used by the arithmetic
forms. Every payload is read through its occupied physical row.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator

open CoulombDynamics.Model CoulombDynamics.Frame
open scoped Classical


open CoulombDynamics.Execution CoulombDynamics.Workspace CoulombDynamics.Leaf.Formula
open CoulombDynamics.Partition CoulombDynamics.Leaf.Rates
set_option synthInstance.maxSize 2048

variable {n m g q b w d s : ℕ} {z : FinalTime.Stage} {p : Parameters} {T : ℝ}
  {r : ScalarSample p T b}


namespace Branch

structure WindowData (R : ℕ) (B : Branch z r n m g q w d s) where
  index : B.V → ℕ
  slots : ℕ
  lo : B.count ≤ slots
  hi : slots ≤ w
  pos : 0 < slots
  small : B.count < 2^R
  factor : B.den < 2^R

namespace WindowData
variable {R : ℕ} {B : Branch z r n m g q w d s} (D : WindowData R B)

def array (x : Config n m g) : Bits (Window.Array w R m g) :=
  Window.store B.catalog.pack B.catalog.decode B.embedding D.index
    (Source.src r R) w 1 D.slots B.den (fun i => x i.val)

def headerAt (hw : 0 < w) (k : Fin 5) (j : Fin R) : Window.Array w R m g :=
  (⟨0,hw⟩,.inl (.inr (.inr (.inr (k,j)))))

theorem counter (hw : 0 < w) (x : Config n m g) :
    value (fun j => D.array x (headerAt hw 2 j)) = B.count := by
  have hv : (fun j => D.array x (headerAt hw 2 j)) = digits R B.count := by
    funext j
    unfold array Window.store headerAt
    simp only [Window.row,ite_eq_left D.pos]
    split <;> rfl
  rw [hv,value_digits,Nat.mod_eq_of_lt D.small]

theorem multiplier (hw : 0 < w) (x : Config n m g) :
    value (fun j => D.array x (headerAt hw 3 j)) = B.den := by
  have hv : (fun j => D.array x (headerAt hw 3 j)) = digits R B.den := by
    funext j
    unfold array Window.store headerAt
    simp only [Window.row,ite_eq_left D.pos]
    split <;> rfl
  rw [hv,value_digits,Nat.mod_eq_of_lt D.factor]

theorem first_on (hw : 0 < w) (x : Config n m g) :
    D.array x (WindowSpec.head m g R hw) = 1 := by
  unfold array Window.store WindowSpec.head
  simp only [Window.row,ite_eq_left D.pos]
  split <;> rfl

def headerLane (i : Fin w) (r : Bool) (j : Window.Position R) : Window.Array w R m g :=
  (i,.inr (r,.inl j))

def dataLane (i : Fin w) (r : Bool) (j : RecordWires m g) : Window.Array w R m g :=
  (i,.inr (r,.inr j))

theorem header_row (x : Config n m g) (i : Fin w) (u : Bool) (hi : i.val < B.count) :
    D.array x ∘ headerLane i u =
      Payload.metadata r R (B.catalog.decode (B.embedding ⟨i.val,hi⟩) u) := by
  funext j
  unfold array Window.store headerLane
  simp only [Function.comp_apply,Window.row,ite_eq_left (hi.trans_le D.lo),dite_eq_left hi]
  rfl

theorem data_row (x : Config n m g) (i : Fin w) (u : Bool) (hi : i.val < B.count) :
    D.array x ∘ dataLane i u =
      Payload.quantum x (B.catalog.decode (B.embedding ⟨i.val,hi⟩) u) := by
  funext j
  unfold array Window.store dataLane
  simp only [Function.comp_apply,Window.row,ite_eq_left (hi.trans_le D.lo),dite_eq_left hi]
  let a := B.embedding ⟨i.val,hi⟩
  change Window.payload B.catalog.pack B.embedding (fun l => x l.val) (B.catalog.decode a u) j =
    Payload.quantum x (B.catalog.decode a u) j
  cases hd : B.catalog.decode a u with
  | none => rfl
  | some l =>
    cases l with
    | inr l => rfl
    | inl l =>
      have he := ((B.catalog.correct _ _ _).mp hd).1
      have hv : B.catalog.pack (.inl l) ∈ Set.range B.embedding := ⟨_,he.symm⟩
      rw [Window.payload,dite_eq_left hv]
      rfl
end WindowData

end Branch
end CoulombDynamics.Leaf
