module

public import CoulombDynamics.Workspace.Borrow.LineResources
public import CoulombDynamics.Workspace.Borrow.RestoreSource

/-!
# Preprocessing and online relabeling on the same physical program

Endpoint-only input here uses the n-cell format of LineMarks. The two
input arrays are the line list and the coarse-charge column. Only their
respective completed forms are read while emitting the program. Neither
requires a second array. Costs below concern those two addressing tasks,
separate from the cost of the canonical program generator.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Borrow.Listing.InPlace

open Execution Model CoulombDynamics.FinalTime
open CoulombDynamics.Uniform.Machine CoulombDynamics.Uniform.Walk
open CoulombDynamics.Frame (ScalarSample)
open Lookup.ReadCursor

variable {n m g k d w l r b Q : ℕ} {P : Parameters} {T ε G : ℝ}

def probeCost (Q : ℕ) := Overlay.accessTime Q + 6
def perSource := factor Overlay.combine + 4 + (factor Overlay.recover + 4)
def perRead := constant + factor Overlay.recover + 3 + 6
def perGate := 2 * (factor Turn.code + 1)

def memory (Q : ℕ) := 11*(Q+1) + portSpace Q + Overlay.setupStorage Q +
  Overlay.accessStorage Q + storage Overlay.recover Q + 3*(Q+1)

def words := 11 + (factor Turn.code + 2) + (factor Overlay.combine + 3) +
  (constant + factor Overlay.recover + 3) + factor Overlay.recover + 3

theorem memory_le (Q : ℕ) : memory Q ≤ words*(Q+1) := by
  unfold memory words
  obtain ⟨_,h₁,_,h₂⟩ := Overlay.costs_in_place 0 Q
  have h₃ := (costs Overlay.recover 1 Q).2
  have h₄ := space_per_gate Q
  simp only [Nat.add_mul] at *
  omega

def trafficCost {D A : Type} (e : Pairing n k) (p : Program (Wires n D A))
    (s Q requests : ℕ) :=
  probes k (raw e) + (Overlay.setupTime s + Overlay.resetTime s) +
  (p.map portTime).sum + requests*probeCost Q

theorem traffic_le_total {D A : Type} (e : Pairing n k) (p : Program (Wires n D A))
    (s Q requests : ℕ) :
    trafficCost e p s Q requests ≤ 9*n + perSource*s + p.length*perGate +
      requests*(perRead*(Q+1)) := by
  refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (probes_le e) ?_) (time_total p))
    (Nat.mul_le_mul_left _ ?_)
  · rw [perSource,Nat.add_mul]
    exact Nat.add_le_add (Overlay.costs_in_place s Q).1 (Overlay.reset_cost s)
  rw [probeCost,perRead,Nat.add_mul]
  exact Nat.add_le_add (Overlay.costs_in_place s Q).2.2.1 (by omega)

variable (v : ScalarSample P T b)

theorem emission (hk : 2*k ≤ n) (hn : n ≤ 2^Q) (hN : 2*v.records n ≤ 2^Q)
    (h : Scheduled (Paired (donors n k hk)) (lab P T : Op n m g) ε w G d l r) :
    ∃ p : DataProgram n m g w, ∃ z : Uniform.Walk l r r p, (p.length:ℝ) ≤ G ∧
      memory Q ≤ words*(Q+1) ∧
      ∀ e : Pairing n k, ∀ y : Table n, ∀ hy : y = completeTable k (raw e),
      ∀ a : Overlay.Bank P.sources, a = Overlay.slots v Q →
        let x := fromTable e y hy
        let q := mapProgram k x.labels p
        (restored k y).line = raw e ∧ Overlay.reset Q a = Overlay.raw v ∧
        (∀ u i, original (consecutive n v.Replica) (Leaf.Source.src v u)
          (catalog n (Uniform.replicaOrder v)) i = Lookup.StaticSource.packed v n Q u a i) ∧
        (∀ requests, trafficCost e p P.sources Q requests ≤
          9*n + perSource*v.records n + p.length*perGate + requests*(perRead*(Q+1))) ∧
        Clean (legal n m g _) (Paired e) q (lab P T) ε ∧
        Program.Printable r q ∧ q.length = p.length ∧ RunsIn q d ∧
        ∀ {β : Type} (consume : β → Gate (Wires n (RecordWires m g) (Fin w)) → β) (u : β),
          z.feed (x.forward hn consume) (fuel l r) u = (q.foldl consume u,0) := by
  obtain ⟨p,z,hg,_,_,ha⟩ := arbitrary_input hk hn h
  refine ⟨p,z,hg,memory_le _,?_⟩
  intro e y hy a he
  subst a
  refine ⟨by rw [hy,restored_eq],Overlay.restored v hN,
    Lookup.StaticSource.packed_eq v hN,?_,(ha e).2 (fromTable e y hy)⟩
  intro requests
  exact (traffic_le_total ..).trans
    (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_left
      (Nat.mul_le_mul_left _ (Lookup.sources_le v n)) _) _) _)

end CoulombDynamics.Workspace.Borrow.Listing.InPlace
