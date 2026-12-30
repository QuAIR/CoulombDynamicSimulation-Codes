module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Workspace.Borrow.Compact

/-!
# Dynamic starting address for one streamed block

The previous selected count is recomputed by scanning original
addresses. A binary slide brings the destination to position zero,
and the reverse slide and reverse count return all temporary wires.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Borrow.Block

open Execution Function.Embedding Fin.NatCast
set_option synthInstance.maxSize 16384

variable {n m w : ℕ} {X Y I : Type}

abbrev StreamPool (m w : ℕ) := PackPool m w ⊕ Fin w ⊕ ScoreScratch m w ⊕ Routing.Pool 1
abbrev StreamWires (n : ℕ) (I X : Type) (m w : ℕ) := (Fin n × I) ⊕ X ⊕ StreamPool m w

def streamState (m w : ℕ) (x : Bits X) (u : Fin n → Bits I) (a : ℕ := 0) :
    Bits (StreamWires n I X m w) :=
  triple (Function.uncurry u) x (triple 0 (digits w a) 0)

def onCount : Routing.CountWires X m w ↪ StreamWires n I X m w where
  toFun
    | .inl (.inl i) => .inr (.inr (.inr (.inl i)))
    | .inl (.inr i) => .inr (.inr (.inr (.inr (.inl (.inl i)))))
    | .inr (.inl i) => .inr (.inl i)
    | .inr (.inr i) => .inr (.inr (.inr (.inr (.inl (.inr i)))))
  inj' := by rintro ((i|i)|i|i) ((j|j)|j|j) h <;> simp_all

def onSlide : Routing.ControlledWires (Fin n × I) (Fin w) 1 ↪ StreamWires n I X m w where
  toFun
    | .inl i => .inl i
    | .inr (.inl i) => .inr (.inr (.inr (.inl i)))
    | .inr (.inr i) => .inr (.inr (.inr (.inr (.inr i))))
  inj' := by rintro (i|i|i) (j|j|j) h <;> simp_all

def onCompact : PackWires n I X m w ↪ StreamWires n I X m w :=
  sumMap (Function.Embedding.refl _) (sumMap (Function.Embedding.refl _) inl)

def readShift (j : Fin w) : Routing.Guard (Fin w) 1 :=
  ⟨Network.bit j,by simp⟩

variable [Fintype I] [Address I] [DecidableEq I] [Fintype X] [DecidableEq X] [NeZero n]
  (d : Y → Bits I) (l : List (Block n X m Y)) (b : Block n X m Y)

def align (I : Type) [Fintype I] [Address I] (w : ℕ) : Code (StreamWires n I X m w) :=
  Code.onWires onCount (Routing.countCode w (testAt l)) ++
    Code.onWires onSlide (Routing.slide (readShift (w:=w)) n I)

def insert (w : ℕ) : Code (StreamWires n I X m w) :=
  align l I w ++ Code.onWires onCompact (compact d b w) ++ Code.inverse (align l I w)

def blockCost (n m w v r : ℕ) :=
  2*(r*n*Routing.tickCost m w + w*(4*1+2+30*n*v)) +
    (2*(w*n*Routing.fuseCost m w v) + n*(4*m+2+5*v))

omit [DecidableEq I] in
theorem insert_length (w : ℕ) {r : ℕ} (hr : l.length ≤ r) :
    (insert d l b w).length ≤ blockCost n m w (Fintype.card I) r := by
  simp only [insert,List.length_append,Code.length_onWires,Code.length_inverse,
    align,blockCost]
  have hc := Routing.count_length w (testAt l)
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at hc
  have hh := hc.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right n hr))
  have := Routing.slide_length (readShift (w:=w)) n I
  have := compact_length d b w
  omega

theorem align_moves (x : Bits X) (u : Fin n → Bits I) (ha : (collect x l).length < 2^w) :
    Moves (align l I w) (streamState m w x u)
      (streamState m w x (fun i => u (i+((collect x l).length:Fin n))) (collect x l).length) := by
  let a := (collect x l).length
  have hc := Routing.count_moves w (testAt l) x
  rw [collect_count] at hc
  have ht : Moves (Code.onWires onCount (Routing.countCode w (testAt l)))
      (streamState m w x u) (streamState m w x u a) := by
    apply Moves.onWires
    · convert hc using 1 <;> funext j <;> rcases j with (j|j)|j|j <;> rfl
    rw [rest_eq_iff]
    rintro (j|j|j|j|j) hj
    · rfl
    · rfl
    · rfl
    · exact False.elim (hj ⟨.inl (.inl j),rfl⟩)
    rfl
  refine ht.append ?_
  apply Moves.onWires
  · have hs := Routing.slide_moves (readShift (w:=w)) (digits w a) u
    have he : Routing.shiftWord readShift (digits w a) = digits w a := rfl
    rw [he,value_digits,Nat.mod_eq_of_lt ha] at hs
    convert hs using 1 <;> funext j <;> rcases j with j|j|j <;> rfl
  rw [rest_eq_iff]
  rintro (j|j) hj
  · exact False.elim (hj ⟨.inl j,rfl⟩)
  rfl

theorem insert_moves (hn : n < 2^w) (x : Bits X)
    (h : (collect x l).length + (chosen x b).length ≤ n) :
    Moves (insert d l b w) (streamState m w x (tableRows n d (collect x l)))
      (streamState m w x (tableRows n d (collect x l ++ chosen x b))) := by
  have ha : (collect x l).length < 2^w := by omega
  refine ((align_moves l x _ ha).append ?_).append (align_moves l x _ ha).inverse
  apply Moves.onWires
  · let a := (collect x l).length
    have he : (fun i : Fin n => tableRows n d (collect x l ++ chosen x b) (i+(a:Fin n))) =
        (fun i => tableRows n d (collect x l) (i+(a:Fin n)) + tableRows n d (chosen x b) i) :=
      funext (table_append d _ _ h)
    rw [he]
    convert compact_moves d b hn x (fun i => tableRows n d (collect x l) (i+(a:Fin n))) using 1
      <;> funext i <;> rcases i with i|i|i <;> rfl
  rw [rest_eq_iff]
  rintro (j|j) hj
  · exact False.elim (hj ⟨.inl j,rfl⟩)
  rfl

end CoulombDynamics.Workspace.Borrow.Block
