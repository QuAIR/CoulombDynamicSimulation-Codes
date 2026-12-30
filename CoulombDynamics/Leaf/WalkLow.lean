module

public import CoulombDynamics.Leaf.WalkWord
public import CoulombDynamics.Leaf.Low

/-!
# Reel semantics of the direct selector

The single collision uses slot zero. A support of more than two
packed records is rejected before reading any transfer data.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator

open CoulombDynamics.Model CoulombDynamics.Frame
open scoped Classical


namespace Walk
open Slots

variable {σ V : Type*} {n m g s J q k N : ℕ} {pack : Label n σ → V} {t : Finset V}
  (L : Lookup (Position q) pack t)

variable [Fintype σ] [DecidableEq σ] [DecidableEq V]

def direct (L : Lookup (Position q) pack t) (s : ℕ) (p : Parameters)
    (S : Charges σ) (κ u : ℝ) (v : Assignment (Position q) 1) : Walk m (Position q) :=
  if t.card ≤ 2 then
    (word L v (hit s p 0 0 false (L.marker S) (v 0) 0)).picture κ
      (bareDivisor (recordCount n σ) (p.cutoff m)) u
  else stop

theorem direct_correct (p : Parameters) (S : Charges σ) (hm : 1 ≤ m)
    (hN : 1 ≤ recordCount n σ) (hs : 8 ≤ s) (κ u : ℝ) (v : Assignment (Position q) 1) :
    Realizes L (direct L s p S κ u v) (bareBlock (g:=g) p S L hm hN κ u)
      (fun r => (v,r 0)) {0} s 1 := by
  unfold direct bareBlock
  by_cases he : t.card ≤ 2
  · rw [dite_eq_left he,ite_eq_left he]
    apply Realizes.cast
    apply Realizes.relax
    apply Realizes.picture
    apply realizes_word
    intro hv
    have ha : L.available (v 0) :=
      ⟨⟨(hv.1 0).1,Lookup.left_mem hv.2 0⟩,⟨(hv.1 0).2,Lookup.right_mem hv.2 0⟩⟩
    exact hit_bare p S hm hs ha 0
  · rw [dite_eq_right he,ite_eq_right he]
    apply Realizes.cast
    apply Realizes.rejected
    exact fun _ _ => Scaled.score_zero _ _

end Walk
end CoulombDynamics.Leaf
