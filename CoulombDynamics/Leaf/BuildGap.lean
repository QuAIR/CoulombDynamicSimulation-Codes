module

public import CoulombDynamics.Leaf.GapStep

/-!
# Compiling energy filters and free phases

Each operation wraps one copy of the child script with a snapshot
and a final score update. The declared bound is additive over nesting.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator

open CoulombDynamics.Model CoulombDynamics.Frame
open scoped Classical


open CoulombDynamics.Leaf.Expr CoulombDynamics.Leaf.Formula
namespace Walk

variable {X : Type*} {I : Type} {E : X → I → ℤ} {a b d j m q : ℕ}
  {U W : X → Walk m (Position q)} {A : X → Prop} {p : X → Polar} {v : X → ℝ}

open GapStep

def gapCost (q k r t : ℕ) := 16*k+16*r+2*t+10*measureCost q+160

namespace Builds
variable {κ R t : X → ℝ} {l : ℕ}

def pass (h : Builds E (a+1) b U) (ha : a < 2*q+4)
    (hk : Scalar E d κ) (hr : Scalar E j R) :
    Builds E a (b+gapCost q d j 0) (fun x => (U x).pass (κ x) (R x)) := by
  obtain ⟨K,hK,hk⟩ := hk
  obtain ⟨V,hV,hr⟩ := hr
  let i : Mark q := ⟨a,ha⟩
  let f (u : X) (x y : Position q → Lattice) := Polar.scalar (clip (R u) (gap (κ u) x y))
  have hs := h.snapshot ha _ (low_width (diff i K) (fixed q V)) f (by
    intro u x y r z hz
    rw [low_read,diff_value _ _ hz,fixed_value,hk,hr])
  refine (hs.mono ?_).congr ?_
  · unfold gapCost
    have hw := diff_width i K
    have ht := fixed_width (q:=q) V
    omega
  · intro u
    funext x r
    simp [f,Walk.pass,adjust,Polar.times,Polar.combine_comm]

def band (h : Builds E (a+1) b U) (ha : a < 2*q+4)
    (hk : Scalar E d κ) (hr : Scalar E j R) :
    Builds E a (b+gapCost q d j 0) (fun x => (U x).band (κ x) (R x)) := by
  obtain ⟨K,hK,hk⟩ := hk
  obtain ⟨V,hV,hr⟩ := hr
  let i : Mark q := ⟨a,ha⟩
  let f (u : X) (x y : Position q → Lattice) := Polar.scalar (cut (R u) (gap (κ u) x y))
  have hs := h.snapshot ha _ (band_width (diff i K) (fixed q V)) f (by
    intro u x y r z hz
    rw [band_read,diff_value _ _ hz,fixed_value,hk,hr])
  refine (hs.mono ?_).congr ?_
  · unfold gapCost
    have hw := diff_width i K
    have ht := fixed_width (q:=q) V
    omega
  · intro u
    funext x r
    simp [f,Walk.band,adjust,Polar.times,Polar.combine_comm]

def picture (h : Builds E (a+1) b U) (ha : a < 2*q+4)
    (hk : Scalar E d κ) (hr : Scalar E j R) (ht : Scalar E l t) :
    Builds E a (b+gapCost q d j l) (fun x => (U x).picture (κ x) (R x) (t x)) := by
  obtain ⟨K,hK,hk⟩ := hk
  obtain ⟨V,hV,hr⟩ := hr
  obtain ⟨T,hT,ht⟩ := ht
  let i : Mark q := ⟨a,ha⟩
  let f (u : X) (x y : Position q → Lattice) :=
    Polar.picture (Polar.scalar 1) (gap (κ u) x y) (R u) (t u)
  have hs := h.snapshot ha _ (phase_width (diff i K) (fixed q V) (fixed q T)) f (by
    intro u x y r z hz
    rw [← Polar.one_combine ((phase _ _ _).read _),phase_read,diff_value _ _ hz,
      fixed_value,fixed_value,hk,hr,ht])
  refine (hs.mono ?_).congr ?_
  · unfold gapCost
    have hw := diff_width i K
    have hu := fixed_width (q:=q) V
    have hl := fixed_width (q:=q) T
    omega
  · intro u
    funext x r
    simp [f,Walk.picture,adjust,Polar.picture,Polar.times,
      Polar.combine,Polar.phase,Polar.scalar,add_comm,mul_comm]

end Builds
end Walk
end CoulombDynamics.Leaf
