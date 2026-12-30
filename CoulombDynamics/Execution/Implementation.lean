module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Execution.Certified
public import CoulombDynamics.Execution.Resources

/-!
# A common specification for bounded final-time constructions
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Execution

open Fermion Model

variable {n m g w w' d : ℕ} {G G' ε : ℝ} {S : (Config n m g → ℂ) → Prop} {A : Op n m g}

abbrev DataProgram (n m g w : ℕ) := Program (Wires n (RecordWires m g) (Fin w))

/-- The same gate sequence realizes the mathematical map and achieves
the declared resources. Unused work wires are allowed. -/
def ImplementsWithin (S : (Config n m g → ℂ) → Prop) (A : Op n m g)
    (ε : ℝ) (w : ℕ) (G : ℝ) : Prop :=
  ∃ p : DataProgram n m g w,
    Clean (legal n m g (Fin w)) S p A ε ∧ (p.length:ℝ) ≤ G

/-- A bounded implementation may also come with a disjoint-layer schedule. -/
def AtDepth (S : (Config n m g → ℂ) → Prop) (A : Op n m g)
    (ε : ℝ) (w : ℕ) (G : ℝ) (d : ℕ) : Prop :=
  ∃ p : DataProgram n m g w,
    Clean (legal n m g (Fin w)) S p A ε ∧ (p.length:ℝ) ≤ G ∧ RunsIn p d

theorem AtDepth.serial (h : AtDepth S A ε w G d) : ImplementsWithin S A ε w G := by
  obtain ⟨p,hp,hg,_⟩ := h
  exact ⟨p,hp,hg⟩

theorem ImplementsWithin.native (h : ImplementsWithin S A ε w G) :
    ∃ p : DataProgram n m g w, (p.length:ℝ) ≤ G ∧
      Clean (legal n m g (Fin w)) S p A ε ∧ Native.Certified (legal n m g (Fin w)) S p A ε := by
  obtain ⟨p,hp,hg⟩ := h
  exact ⟨p,hg,hp,hp.certified⟩

theorem ImplementsWithin.weaken (h : ImplementsWithin S A ε w G) (hw : w ≤ w')
    (hg : G ≤ G') : ImplementsWithin S A ε w' G' := by
  obtain ⟨p,hp,hc⟩ := h
  refine ⟨_,hp.more (Fin.castLEEmb hw),?_⟩
  rw [Program.length_onWires]
  exact hc.trans hg

theorem ImplementsWithin.restrict {R : (Config n m g → ℂ) → Prop}
    (h : ImplementsWithin S A ε w G) (hs : ∀ ψ, R ψ → S ψ) : ImplementsWithin R A ε w G := by
  obtain ⟨p,hp,hc⟩ := h
  exact ⟨p,hp.restrict hs,hc⟩

theorem ImplementsWithin.of_program {W : Type} [Fintype W] [Address W] [DecidableEq W]
    (p : Program (Wires n (RecordWires m g) W)) (h : Clean (legal n m g W) S p A ε)
    (hw : Fintype.card W ≤ w) (hc : (p.length:ℝ) ≤ G) : ImplementsWithin S A ε w G := by
  let j := (Address.number W).toEmbedding.trans (Fin.castLEEmb hw)
  refine ⟨_,h.more j,?_⟩
  rwa [Program.length_onWires]

theorem AtDepth.of_program {W : Type} [Fintype W] [Address W] [DecidableEq W]
    (p : Program (Wires n (RecordWires m g) W)) (h : Clean (legal n m g W) S p A ε)
    (hw : Fintype.card W ≤ w) (hc : (p.length:ℝ) ≤ G) (hd : RunsIn p d) :
    AtDepth S A ε w G d := by
  let j := (Address.number W).toEmbedding.trans (Fin.castLEEmb hw)
  refine ⟨_,h.more j,?_,hd.map _⟩
  rwa [Program.length_onWires]

end CoulombDynamics.Execution

namespace CoulombDynamics.FinalTime
open Execution Fermion Model

/-- Uniform gate and scratch estimate on the full alternating sector.
Both occurrences of the overhead denote the same fixed polynomial. -/
def FermionBound (g C : ℕ) (r : Overhead) : Prop :=
  ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → ∀ P : Parameters, P.Admissible n C →
    ∀ t ε : ℝ, 0 ≤ t → 0 < ε → ε < 1/2 →
    let j := budgetLog n m t ε
    ImplementsWithin (n:=n) (m:=m) (g:=g) Alternating (lab P t) ε (r j)
      (gateBound (r j) n m P t)

end CoulombDynamics.FinalTime
