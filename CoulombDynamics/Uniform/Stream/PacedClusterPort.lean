module

public import CoulombDynamics.Uniform.Stream.PacedClusterRows
public import CoulombDynamics.Uniform.Stream.ClusterPrefix

/-!
# Streaming clustered outputs without empty dispatches

Every visit of the active packet invokes a callback with a physical
tag. Completion then invokes the short loop of R + 1 phase gates and
delimiters. The period, the short delay and the list of clock words
do not appear in the iteration routine.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Uniform.Clock.Board

open Execution Model Returns Returns.Streaming Stream.Cursor
open Rotation Rotation.Interpreter Cluster

variable {n m g C L k d : ℕ} {r : Overhead} {β : Type}
    (B : Board n m g C L d r) (hn : 1 ≤ n)

def periodLabels (z : ℕ) (p : List (Packet C L d)) : List (Option (Label n m g L r)) :=
  (B.periodsAt hn z p).flatMap (fun v => v.map some ++ [none])

def pacedNext (receive : β → Option (Label n m g L r) → β)
    (x : ℕ × β) (q : Packet C L d) : ℕ × β :=
  let y := B.next (fun v e => receive v (some (B.periodTag hn e))) x q
  (y.1,receive y.2 none)

theorem pacedFold (receive : β → Option (Label n m g L r) → β) (u : β)
    (z : ℕ) (p : List (Packet C L d)) :
    (p.foldl (B.pacedNext hn receive) (z,u)).2 =
      (B.periodLabels hn z p).foldl receive u := by
  induction p generalizing u z with
  | nil => rfl
  | cons q t ih =>
    let row := events B.reference.cap B.reference.rate (B.row z q)
    have hc : B.periodLabels hn z (q::t) =
        ((row.map (B.periodTag hn)).map some ++ [none]) ++
          B.periodLabels hn (B.clock z q .prev) t := rfl
    rw [hc,List.foldl_append,List.foldl_append,List.foldl_map,List.foldl_map]
    simp only [List.foldl_cons,List.foldl_nil,pacedNext,next,Stream.Port.relay,
      Stream.Port.read_eq,Stream.Port.pump_eq,serve_eq]
    exact ih _ _

def pacedSymbols (R : ℕ) (p : List (Packet C L d)) : List (Option (Source (Extra n m g L r))) :=
  ((B.periodLabels hn 0 p).flatMap (convert R)).map (Option.map encodeTag)

/-- A single iteration requires one packet and the small clock accumulator. -/
def pacedTurn (R b : ℕ) (receive : β → Option (Entry (Extra n m g L r) b) → β)
    (q : Packet C L d) : ℕ × β → ℕ × β := fun v =>
  B.pacedNext hn (forward R (fun x t => receive x
    (t.map (fun j => Bank.render (charge r L) b (encodeTag j))))) v q

def pacedPeriodic (R b : ℕ) (receive : β → Option (Entry (Extra n m g L r) b) → β)
    (u : β) (q : Packet C L d) (k : ℕ) :=
  ((B.pacedTurn hn R b receive q)^[k] (0,u)).2

theorem paced_admitted (R : ℕ) (p : List (Packet C L d)) :
    ∀ t ∈ B.pacedSymbols hn R p, Allowed (charge r L) t := by
  intro t ht s hs
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp ht
  obtain ⟨i,_,rfl⟩ := Option.map_eq_some_iff.mp hs
  exact pack_admitted i

theorem paced_periodic_eq (R b : ℕ) (receive : β → Option (Entry (Extra n m g L r) b) → β)
    (u : β) (q : Packet C L d) (k : ℕ) :
    B.pacedPeriodic hn R b receive u q k =
      ((B.pacedSymbols hn R (List.replicate k q)).map (Option.map (generate b))).foldl receive u := by
  unfold pacedPeriodic pacedTurn
  rw [repeat_fold,B.pacedFold,forward_eq]
  have he : (B.pacedSymbols hn R (List.replicate k q)).map
      (Option.map (Bank.render (charge r L) b)) =
      (B.pacedSymbols hn R (List.replicate k q)).map (Option.map (generate b)) := by
    apply List.map_congr_left
    rintro (_|s) hs
    · rfl
    exact congrArg some (Bank.generate_eq (B.paced_admitted hn R _ _ hs s rfl) b)
  rw [← he,pacedSymbols,List.foldl_map,List.foldl_map]
  simp only [Option.map_map]
  rfl

theorem paced_periodic_physical (R b : ℕ) (receive : β → Option (Gate (Extra n m g L r)) → β)
    (u : β) (q : Packet C L d) (k : ℕ) :
    B.pacedPeriodic hn R b (fun v t => receive v (t.map fun j => (Rotation.read j).gate)) u q k =
      ((B.pacedSymbols hn R (List.replicate k q)).map (Option.map (finiteGate b))).foldl receive u := by
  rw [B.paced_periodic_eq,List.foldl_map,List.foldl_map]
  simp only [Option.map_map]
  rfl

theorem periodLabels_eq (h : ℝ) (z : ℕ) (p : List (Packet C L d)) :
    (B.periodLabels hn z p).map (Option.map Tagged.gate) = marked (B.periodRun hn h z p) := by
  rw [periodLabels,periodRun]
  generalize B.periodsAt hn z p = t
  induction t with
  | nil => rfl
  | cons a t ih =>
    rw [List.flatMap_cons,List.map_append,ih,List.map_cons,marked_cons,List.map_append,
      List.map_map,List.map_map,List.append_assoc]
    rfl

theorem paced_symbols_eq (h a : ℝ) (R : ℕ) (p : List (Packet C L d)) :
    (B.pacedSymbols hn R p).map (Option.map interpret) =
      marked (expand a R (B.periodRun hn h 0 p)) := by
  rw [pacedSymbols,List.map_map]
  refine Eq.trans ?_ (convert_eq a R (B.periodLabels_eq hn h 0 p))
  apply List.map_congr_left
  rintro (_|s) _
  · rfl
  exact congrArg some (interpret_pack s)

theorem periodsAt_append (z : ℕ) (p t : List (Packet C L d)) :
    ∃ y, B.periodsAt hn z (p++t) = B.periodsAt hn z p ++ y := by
  induction p generalizing z with
  | nil => exact ⟨_,rfl⟩
  | cons q p ih =>
    obtain ⟨y,hy⟩ := ih (B.clock z q .prev)
    refine ⟨y,?_⟩
    rw [List.cons_append,periodsAt,periodsAt,List.cons_append,hy]

theorem periodsAt_take (z i : ℕ) (p : List (Packet C L d)) :
    B.periodsAt hn z (p.take i) = (B.periodsAt hn z p).take i := by
  induction p generalizing z i with
  | nil => cases i <;> rfl
  | cons q p ih =>
    cases i with
    | zero => rfl
    | succ i =>
      rw [List.take_succ_cons,periodsAt,periodsAt,List.take_succ_cons,ih]

theorem paced_symbols_take (h a : ℝ) (R : ℕ) {j : ℕ} (hj : j ≤ k) (q : Packet C L d) :
    (B.pacedSymbols hn R (List.replicate j q)).map (Option.map interpret) =
      marked ((expand a R (B.periodRun hn h 0 (List.replicate k q))).take (j*(R+1))) := by
  rw [B.paced_symbols_eq hn h a,← expand_take,periodRun,periodRun,← List.map_take,
    ← B.periodsAt_take,List.take_replicate,min_eq_left hj]

theorem paced_initial (R : ℕ) {j : ℕ} (hj : j ≤ k) (q : Packet C L d) :
    ∃ x, B.pacedSymbols hn R (List.replicate k q) = B.pacedSymbols hn R (List.replicate j q) ++ x := by
  have he : List.replicate k q = List.replicate j q ++ List.replicate (k-j) q := by
    rw [← List.replicate_add,Nat.add_sub_of_le hj]
  obtain ⟨y,hy⟩ := B.periodsAt_append hn 0 (List.replicate j q) (List.replicate (k-j) q)
  simp only [he,pacedSymbols,periodLabels,hy,List.flatMap_append,List.map_append]
  exact ⟨_,rfl⟩

end CoulombDynamics.Uniform.Clock.Board
