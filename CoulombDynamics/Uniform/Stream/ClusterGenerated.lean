module

public import CoulombDynamics.Uniform.Stream.ClusterBatch

/-!
# Error reserve and finite words for the recurring packet

The gate cost, cursor size and numerical precision depend on the
number of active periods. Every physical output, including the ones
between the period endpoints, has a nonempty gate segment.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Uniform.Clock.Cluster

open Execution Model Returns Returns.Streaming FinalTime.Builder
open Returns.Example Rotation
open CoulombDynamics.Frame (unitError unitError_pos)
open FinalTime (operationBits operationError)

variable {n m g C L k R d : ℕ} {r : Overhead}
  {P : Parameters} {ε h a : ℝ} {B : Board n m g C L d r} {q : Packet C L d}

def Produced (P : Parameters) (h a : ℝ) (k R : ℕ) (ε : ℝ)
    (B : Board n m g C L d r) (q : Packet C L d) : Prop :=
  let G := returnBound (periodBudget r L) n m k P 1
  let gaps := repeatBlock (cluster h a R) k
  let b := operationBits (periodBudget r) L+1
  let input := List.replicate k q
  let t := B.extended R input
  B.Priced P (List.replicate k h) input ∧
  ∃ l : Run n m g (r L+1), t.map (Option.map interpret) = marked l ∧
    B.Aligned q k R l ∧
    RunSpec P B.mode ε gaps G l ∧
    Traffic P k 1 (periodBudget r) (periodCharge r) L l ∧
    ∃ u : Run n m g (r L+1), t.map (Option.map (finiteGate b)) = marked u ∧
      (∀ {β : Type} (receive : β → Option (Gate (Board.Extra n m g L r)) → β) (v : β),
        B.periodic R b (fun x y => receive x (y.map fun j => (Rotation.read j).gate)) v q k =
          (marked u).foldl receive v) ∧
      Rendering P k 1 (periodBudget r) (periodCharge r) L b (charge r L) l u ∧
      Encoded b (charge r L) u ∧ Edits (unitError b) l u ∧
      (∀ z ∈ u, 1 ≤ z.gates.length) ∧ RunSpec P B.mode ε gaps G u ∧
      ∀ v, Edits (unitError b) u v → (∀ z ∈ v, 1 ≤ z.gates.length) ∧ RunSpec P B.mode ε gaps G v

theorem Batch.generated (x : Batch P h a k R ε B q) (hi : FinalTime.Instance P n m C 1 ε)
    (hL : budgetLog n m 1 ε ≤ L) (hk : 1 ≤ k) (hK : k ≤ 2^L) :
    Produced P h a k R ε B q := by
  let gaps := repeatBlock (cluster h a R) k
  let G := returnBound (periodBudget r L) n m k P 1
  let u := operationBits (periodBudget r) L
  obtain ⟨hprice,l,he,hal,⟨hl,hg,hc,_⟩,hsrc,hemit⟩ := x
  have h₀ : CleanReturns (recordCode m g) B.mode P ε l :=
    Timeline.Along.imp hc (fun _ _ h => h.weaken (by linarith [hi.accuracy]))
  have hr : Reserved P B.mode ε (unitError u) (charge r L) l := by
    refine ⟨fun z hz => (hsrc z hz).2,(unitError_pos _).le,_,hc,?_⟩
    have hx := FinalTime.cumulative_error hi hL (hg.trans (size_bounds hi hL hK (periodBudget r)).2)
    change _ + _ * operationError (periodBudget r) L ≤ _
    linarith
  have hs₀ : RunSpec P B.mode ε gaps G l := ⟨hl,hg,h₀,h₀.reduced,h₀.certified⟩
  have ht : Traffic P k 1 (periodBudget r) (periodCharge r) L l :=
    Emit.traffic (r:=periodBudget r) (s:=periodCharge r) hemit hi hL hk hK
  have ha := B.extended_admitted R (List.replicate k q)
  obtain ⟨y,hy,hen,hed⟩ := render_marked (u+1) he ha
  have h₂ : unitError (u+1) + unitError (u+1) ≤ unitError u := by
    rw [unitError,unitError,pow_succ]
    field_simp
    linarith
  have h₁ := (le_add_of_nonneg_right (unitError_pos _).le).trans h₂
  have hpos := nonempty_edits hed (fun z hz => (hsrc z hz).1)
  refine ⟨hprice,l,he,hal,hs₀,ht,y,hy,?_,Trace.synchronize he ha hy ht.2,hen,hed,hpos,
    hr.correct hs₀ (hed.mono h₁),fun v hv =>
      ⟨nonempty_edits hv hpos,hr.correct hs₀ ((hed.trans hv).mono h₂)⟩⟩
  intro β receive v
  exact (B.periodic_physical R (u+1) receive v q k).trans (congrArg (fun w => w.foldl receive v) hy)

end CoulombDynamics.Uniform.Clock.Cluster
