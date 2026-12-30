module

public import CoulombDynamics.Endpoints.SharedWord

/-!
# Theorem 1 from a common set of signed input codes
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.FinalTime

open Model Execution CoulombDynamics.Frame CoulombDynamics.Uniform

open Fermion Workspace.Borrow Uniform.Clock

/-- A family indexed by the integer rows, even before the physical
instance is selected from among all instances that could produce them.
The two logarithmic scales here are the observed index and the internal
index used for the common dyadic representative. -/
theorem shared (g C c : ℕ) (hg : 1 ≤ g) :
    ∃ f s a t : Overhead, ∀ {n m L : ℕ} (x : Reading), x.Possible n m C L →
      (∀ k, Reading.Reader.Answers x C L (Reading.digits C L) k) ∧
      let b := Reading.digits C L
      let q := witness (x.model b) (x.time b)
      let e := halfSample (fun k => DyadicSample.ofFloor k (Reading.tolerance L))
      ∃ i, Stop (fun k => (e k).code) i ∧ i ≤ 2*L+9 ∧
        Startup.Produces n m 1 q e i ∧
        let j := readIndex n m q e i
        j ≤ 2*L+9 ∧
        SharedWord (Labelled (n:=n) (m:=m) (g:=g)) x C L .full f j ∧
        SharedWord (Labelled (n:=n) (m:=m) (g:=g)) x C L .scan s j ∧
        (∀ l, n ≤ c*l → ∀ z : Pairing n l,
          SharedWord (Paired z (α:=Record m g)) x C L .borrowed a j) ∧
        SharedWord (Alternating (R:=Fin n) (ι:=Record m g)) x C L .borrowed t j := by
  obtain ⟨f,s,a,t,h⟩ := prepared g (2*C) c hg
  refine ⟨f,s,a,t,?_⟩
  intro n m L x hx
  refine ⟨Reading.Reader.all_queries hx,?_⟩
  intro b q e
  obtain ⟨i,hi,hi',hstart,h₁,h₂,h₃,h₄⟩ :=
    h hx.instance_time q (fun k => DyadicSample.ofFloor k (Reading.tolerance L))
  have hlog := hx.logs.1
  exact ⟨i,hi,hi'.trans (by omega),hstart,h₁.2.1.trans (by omega),
    share hx h₁,share hx h₂,fun k hk y => share hx (h₃ k hk y),share hx h₄⟩

end CoulombDynamics.FinalTime
