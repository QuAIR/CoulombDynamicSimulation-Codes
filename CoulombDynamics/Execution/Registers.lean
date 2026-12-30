module

public import CoulombDynamics.Execution.Clean
public import CoulombDynamics.Execution.Composition
public import CoulombDynamics.Model.Picture
public import Mathlib.Data.Nat.Log
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Physical wires of the original records

Upper bounds use ordinary little-endian codes for each axis and spin.
The lower bound permits an arbitrary injection into each record and any
finite type of workspace wires.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Execution

open Matrix Model

abbrev FieldBits (a : ℕ) := Fin (Nat.clog 2 a)
abbrev RecordWires (m g : ℕ) := (Fin 3 × FieldBits (2*m+1)) ⊕ FieldBits g

def binaryCode (a : ℕ) : Fin a ↪ Bits (FieldBits a) :=
  (Fin.castLEEmb (Nat.le_pow_clog (b:=2) (by decide) a)).trans finFunctionFinEquiv.symm.toEmbedding

theorem binary_digit (a : ℕ) (x : Fin a) (j : FieldBits a) :
    (binaryCode a x j).val = x.val / 2 ^ j.val % 2 := rfl

def recordCode (m g : ℕ) : Record m g ↪ Bits (RecordWires m g) where
  toFun x := Sum.elim (fun i => binaryCode _ (x.1 i.1) i.2) (binaryCode _ x.2)
  inj' := by
    intro x y h
    apply Prod.ext
    · funext k
      exact (binaryCode _).injective (funext fun j => congrFun h (.inl (k,j)))
    · exact (binaryCode _).injective (funext fun j => congrFun h (.inr j))

@[simp] theorem card_recordWires (m g : ℕ) :
    Fintype.card (RecordWires m g) = 3 * Nat.clog 2 (2*m+1) + Nat.clog 2 g := by
  simp [RecordWires, FieldBits]

abbrev Data (n : ℕ) (D : Type) := Fin n × D
abbrev Wires (n : ℕ) (D W : Type) := Data n D ⊕ W

variable {n m g : ℕ} {D W : Type} {α : Type}

def records (n : ℕ) (e : α ↪ Bits D) : (Fin n → α) ↪ Bits (Data n D) where
  toFun x i := e (x i.1) i.2
  inj' := fun _ _ h => funext fun i => e.injective (funext fun j => congrFun h (i,j))

def pad (D W : Type) : Bits D ↪ Bits (D ⊕ W) where
  toFun x := Sum.elim x (fun _ => 0)
  inj' := fun _ _ h => funext fun i => congrFun h (.inl i)

def initial (n : ℕ) (W : Type) (e : α ↪ Bits D) : (Fin n → α) ↪ Bits (Wires n D W) :=
  (records n e).trans (pad _ W)

abbrev legal (n m g : ℕ) (W : Type) : Config n m g ↪ Bits (Wires n (RecordWires m g) W) :=
  initial n W (recordCode m g)

@[simp] theorem initial_record (x : Fin n → α) (e : α ↪ Bits D) (i : Fin n) (j : D) :
    initial n W e x (.inl (i,j)) = e (x i) j := rfl

@[simp] theorem initial_work (x : Fin n → α) (e : α ↪ Bits D) (w : W) :
    initial n W e x (.inr w) = 0 := rfl

@[simp] theorem card_wires (n : ℕ) (D W : Type) [Fintype D] [Fintype W] :
    Fintype.card (Wires n D W) = n * Fintype.card D + Fintype.card W := by
  simp [Wires, Data]

def recordAt (D : Type) (i : Fin n) : D ↪ Data n D := ⟨fun j => (i,j), fun _ _ h =>
  congrArg Prod.snd h⟩

def dataWires (n : ℕ) (D W : Type) : Data n D ↪ Wires n D W := Function.Embedding.inl

def cell (D W : Type) (i : Fin n) : D ↪ Wires n D W :=
  (recordAt D i).trans (dataWires _ _ _)

theorem apart_records {i j : Fin n} (h : i ≠ j) (D W : Type) :
    Apart (cell D W i) (cell D W j) := by
  intro s t he
  exact h (congrArg Prod.fst (Sum.inl.inj he))

def owner : Wires n D W → Option (Fin n)
  | .inl (i,_) => some i
  | .inr _ => none

namespace Program

variable [DecidableEq D] [DecidableEq W]

def touched (p : Program (Wires n D W)) : Finset (Fin n) :=
  ((support p).image owner).eraseNone

def untouchedRecords (p : Program (Wires n D W)) : Finset (Fin n) := (touched p)ᶜ

theorem card_touched (p : Program (Wires n D W)) : (touched p).card ≤ 2 * p.length := by
  exact le_trans (Finset.card_eraseNone_le _) <| Finset.card_image_le.trans (card_support p)

theorem card_untouched (p : Program (Wires n D W)) :
    n ≤ (untouchedRecords p).card + 2 * p.length := by
  rw [untouchedRecords, Finset.card_compl, Fintype.card_fin]
  have := card_touched p
  omega

theorem record_avoided (p : Program (Wires n D W)) {i : Fin n} (h : i ∈ untouchedRecords p)
    (j : D) : cell D W i j ∉ support p := by
  intro hj
  apply Finset.mem_compl.mp h
  rw [touched, Finset.mem_eraseNone]
  exact Finset.mem_image.mpr ⟨cell D W i j,hj,rfl⟩

end Program
end CoulombDynamics.Execution
