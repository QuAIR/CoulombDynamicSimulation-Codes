module

public import CoulombDynamics.Returns.Streaming.Finite

/-!
# Prefix semantics on the original wires in arbitrary larger workspaces

The data record injection is fixed. A single physical timeline can be
tested at all marked cuts, also after extending its scratch embedding.
There is no reset between cuts. The trace-distance and reference bounds
refer to the very same prefix and the same elapsed time.
-/

@[expose] public section
noncomputable section

namespace CoulombDynamics.Returns

universe u

open Execution Fermion Model

variable {n m g K w : ℕ} {P : Parameters} {b : Picture} {h ε : ℝ}
    {D U W : Type}

namespace Timeline

/-- Relabel the workspace while leaving the original record wires fixed. -/
def expand (j : U ↪ W) (l : Timeline (Wires n D U)) : Timeline (Wires n D W) :=
  l.map fun z => ⟨z.gap,Program.onWires (moreWork n D j) z.gates⟩

theorem expanded_gaps (j : U ↪ W) (l : Timeline (Wires n D U)) :
    (expand j l).gaps = l.gaps := by
  rw [gaps, expand, List.map_map]
  rfl

theorem expanded_word (j : U ↪ W) (l : Timeline (Wires n D U)) :
    (expand j l).word = Program.onWires (moreWork n D j) l.word := by
  induction l with
  | nil => rfl
  | cons z l ih =>
    change _ ++ (expand j l).word = _
    rw [ih,word_cons,Program.onWires_append]

theorem uniform_time {X : Type} {l : Timeline X} (hg : l.gaps = List.replicate K h)
    {i : ℕ} (hi : i ≤ K) : elapsed (l.take i) = i*h := by
  rw [elapsed,gaps,List.map_take,← gaps,hg,List.take_replicate,min_eq_left hi,
      List.sum_replicate,nsmul_eq_mul]

end Timeline

variable [Fintype D] [DecidableEq D] [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {e : Record m g ↪ Bits D} {l : Timeline (Wires n D U)}

theorem CleanReturns.more (hl : CleanReturns e b P ε l) (j : U ↪ W) :
    CleanReturns e b P ε (l.expand j) := by
  intro x y he
  let i := x.length
  have hx : x = Timeline.expand j (l.take i) := by
    rw [Timeline.expand,List.map_take]
    change x = (l.expand j).take x.length
    rw [he,List.take_left]
  have ht := (hl (l.take i) (l.drop i) (List.take_append_drop i _).symm).more j
  rw [hx,Timeline.elapsed,Timeline.expanded_gaps,Timeline.expanded_word,List.nil_append]
  rw [List.nil_append] at ht
  exact ht

/-- One marked word suffices for all requested cuts, workspace placements and
reference states. The placement leaves the number of gates unchanged. -/
def EveryCut (e : Record m g ↪ Bits D) (b : Picture) (P : Parameters) (ε : ℝ)
    (K : ℕ) (h : ℝ) (l : Timeline (Wires n D U)) : Prop :=
  ∀ {W : Type} [Fintype W] [DecidableEq W] (j : U ↪ W),
    let k := l.expand j
    k.gaps = List.replicate K h ∧ k.word.length = l.word.length ∧
    ∀ i ≤ K,
      let p := Timeline.word (k.take i)
      let A := target b P (i*h)
      p ++ Timeline.word (k.drop i) = k.word ∧
      Clean (initial n W e) Alternating p A ε ∧ AtCut e p A ε ∧
      ∀ {R : Type u} (ψ : R → Config n m g → ℂ), (∀ r, Alternating (ψ r)) →
        HasSum (fun r => mass (ψ r)) 1 →
        let a := fun r => mass (residual (initial n W e) p A (ψ r))
        Summable a ∧ (∑' r, a r) ≤ ε^2

theorem CleanReturns.every_cut (hl : CleanReturns e b P ε l) (hg : l.gaps = List.replicate K h) :
    EveryCut e b P ε K h l := by
  intro W _ _ j k
  have hk : k.gaps = List.replicate K h := (Timeline.expanded_gaps j l).trans hg
  have he : k.word.length = l.word.length := by
    rw [show k = l.expand j from rfl,Timeline.expanded_word,Program.length_onWires]
  refine ⟨hk,he,?_⟩
  intro i hi p A
  have h₁ : k = k.take i ++ k.drop i := (List.take_append_drop i _).symm
  have hc := (hl.more j) _ _ h₁
  rw [zero_add,List.nil_append,Timeline.uniform_time hk hi] at hc
  refine ⟨?_,hc,AtCut.of_clean hc (target_unitary b P _),?_⟩
  · exact (Timeline.word_append _ _).symm.trans (congrArg Timeline.word h₁.symm)
  · intro R ψ hψ hn
    exact hc.reference ψ hψ hn

open Streaming CoulombDynamics.Frame FinalTime

/-- The word read from the finite output enjoys the prefix estimates even after
arbitrary allowed gate-by-gate synthesis errors. -/
theorem Streaming.FiniteProgram.every_cut {r s : Overhead} {L : ℕ}
    (f : FiniteProgram P n m g b ε (List.replicate K h) w r s L) :
    let a := operationBits r L+1
    let G := returnBound (r L) n m K P (K*h)
    ∃ k : Run n m g w, Encoded a (s L) k ∧ RunSpec P b ε (List.replicate K h) G k ∧
      EveryCut.{u} (recordCode m g) b P ε K h k ∧
      ∀ z, Edits (unitError a) k z → RunSpec P b ε (List.replicate K h) G z ∧
        EveryCut.{u} (recordCode m g) b P ε K h z := by
  obtain ⟨_,_,_,k,_,he,_,hk,hz⟩ := f
  simp only [List.length_replicate,List.sum_replicate,nsmul_eq_mul] at hk hz
  refine ⟨k,he,hk,hk.2.2.1.every_cut hk.1,?_⟩
  intro z h
  exact ⟨hz z h,(hz z h).2.2.1.every_cut (hz z h).1⟩

end CoulombDynamics.Returns
