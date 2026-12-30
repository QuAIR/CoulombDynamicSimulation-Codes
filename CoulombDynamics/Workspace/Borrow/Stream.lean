module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Workspace.Borrow.SlideInsert

/-!
# Streaming all blocks into the compact window

Successive inserts reuse the very same scratch. The explicit gate bound
charges each rescan of earlier blocks. In particular its dependence on
the number of blocks is quadratic, and on the window size linear.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Borrow.Block

open Execution
set_option synthInstance.maxSize 16384

variable {n m w : ℕ} {X Y I : Type} [Fintype I] [Address I] [DecidableEq I]
  [Fintype X] [DecidableEq X] [NeZero n]
  (d : Y → Bits I)

def stream (w : ℕ) (l : List (Block n X m Y)) : List (Block n X m Y) → Code (StreamWires n I X m w)
  | [] => []
  | b::t => insert d l b w ++ stream w (l++[b]) t

omit [DecidableEq I] in
theorem stream_length (w : ℕ) {r : ℕ} (l t : List (Block n X m Y)) (hr : l.length+t.length ≤ r) :
    (stream d w l t).length ≤ t.length * blockCost n m w (Fintype.card I) r := by
  induction t generalizing l with
  | nil => simp [stream]
  | cons b t ih =>
    rw [stream,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm (_ * _)]
    exact Nat.add_le_add (insert_length d l b _ (by omega)) (ih _ (by rw [List.length_cons] at hr; simp; omega))

def streamMemory (m w : ℕ) := Routing.partitionMemory m w + (m+2) +
  (w+((24*w^2+133*w+12+(m+2))+3))

theorem stream_space (m w : ℕ) : Fintype.card (StreamPool m w) ≤ streamMemory m w := by
  have h₁ := Routing.scratch_size m w
  have h₂ := scoreScratch_bound m w
  simp only [StreamPool,PackPool,ScoreScratch,Routing.Pool,Fintype.card_sum,
    Fintype.card_unit,Fintype.card_fin,streamMemory] at h₁ h₂ ⊢
  omega

theorem stream_moves (hn : n < 2^w) (x : Bits X) (l t : List (Block n X m Y))
    (h : (collect x (l++t)).length ≤ n) :
    Moves (stream d w l t) (streamState m w x (tableRows n d (collect x l)))
      (streamState m w x (tableRows n d (collect x (l++t)))) := by
  induction t generalizing l with
  | nil => simp [stream]
  | cons b t ih =>
    rw [stream]
    have hs : (collect x l).length + (chosen x b).length ≤ n := by
      simp only [collect,List.flatMap_append,List.flatMap_cons,List.length_append] at h ⊢
      omega
    have ht := ih (l++[b]) (by simpa using h)
    rw [List.append_assoc,List.singleton_append,
      show collect x (l++[b]) = collect x l ++ chosen x b by simp [collect]] at ht
    exact (insert_moves d l b hn x hs).append ht

theorem load_stream (hn : n < 2^w) (x : Bits X) (t : List (Block n X m Y))
    (h : (collect x t).length ≤ n) :
    Moves (stream d w [] t) (triple 0 x 0)
      (triple (Function.uncurry (tableRows n d (collect x t))) x 0) := by
  have hh := stream_moves d hn x [] t (by simpa using h)
  rw [List.nil_append,show collect x ([] : List (Block n X m Y)) = [] from rfl,table_empty] at hh
  convert hh using 1 <;> funext i <;> rcases i with i|i|i|i|i <;>
    simp [streamState,triple,Function.uncurry]

end CoulombDynamics.Workspace.Borrow.Block
