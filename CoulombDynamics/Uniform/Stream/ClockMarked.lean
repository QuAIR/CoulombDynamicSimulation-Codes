module

public import CoulombDynamics.Uniform.Stream.ClockProvider
public import CoulombDynamics.Uniform.Stream.TaggedBuilt

/-!
# One labelled subroutine per finite laboratory key

The provider itself accepts every key. Correctness on the requested
horizon is expressed separately through `Clock.Valid`, so the generator
never needs an exact test against the real horizon.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Uniform.Clock

open Execution Model Fermion Returns Returns.Streaming FinalTime.Builder

structure Family (I W : Type) (w : ℕ) where
  base : I → Stream (Gate W)
  mark : ∀ i, Marked w (base i)

abbrev MarkedProvider (n m g C L : ℕ) (r : Overhead) :=
  Family (Key C L) (Register n m g (r L)) (r L)

namespace MarkedProvider

variable {n m g C L : ℕ} {P : Parameters} {T δ : ℝ} {r : Overhead}

def fromBuilt {d : Key C L → ℕ}
    (f : ∀ i : Key C L,
      let G := gateBound (r L) n m P (instant i)
      MarkedBuilt (n:=n) (m:=m) (g:=g) Alternating (lab P (instant i)) (3*δ/4)
        (r L) G (d i) (volume n G) (r L)) :
    MarkedProvider n m g C L r where
  base i := (f i).base.walk.code
  mark i := (f i).marked

theorem fromBuilt_valid {d : Key C L → ℕ}
    (f : ∀ i : Key C L,
      let G := gateBound (r L) n m P (instant i)
      MarkedBuilt (n:=n) (m:=m) (g:=g) Alternating (lab P (instant i)) (3*δ/4)
        (r L) G (d i) (volume n G) (r L)) :
    Valid P T δ (fromBuilt f).base := by
  intro i _
  let x := (f i).base
  dsimp only [fromBuilt]
  rw [(f i).base.walk.emit]
  exact ⟨x.clean,x.length,x.printable,x.walk.bound⟩

end MarkedProvider
end CoulombDynamics.Uniform.Clock
