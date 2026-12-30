module

public import CoulombDynamics.Endpoints.Prepared
public import CoulombDynamics.Uniform.Stream.ReturnPass

/-!
# Online circuits for any absolute output schedule including input passes
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics

open Model Execution CoulombDynamics.Frame CoulombDynamics.Uniform Uniform.Clock

namespace Uniform.Clock

open Workspace.Free (axisCost)

variable {n m g C L K : ℕ} {P : Parameters} {r : Overhead} {T ε : ℝ}

/-- One calibrated provider, valid before a picture, any sequence of
return times and any valid integer readings at those times are given. -/
def PreparedReadout (hi : FinalTime.Instance P n m C T ε) (K : ℕ)
    (s : Supply P T) (F : MarkedProvider n m g C L r) : Prop :=
  let a := Nat.clog 2 K
  ∃ (room : 4*axisCost m + (4*L+25) ≤ Returns.Streaming.charge r L) (size : a ≤ L),
    ∀ gaps : List ℝ, gaps.sum = T → gaps.length = K → (∀ t ∈ gaps, 0 < t) →
    ∀ u, Stamp.Names C L a 0 gaps u →
      (∀ x ∈ u, Stamp.Sized C L a x) ∧ ∀ mode : Picture,
      let f := (s.sample (L+7)).prefactor
      let B : Board n m g C L a r := ⟨hi.cutoff,room,size,mode,f.code,F⟩
      B.Prepared hi.electrons P ε gaps u

theorem with_passes {hi : FinalTime.Instance P n m C T ε}
    {h : FinalTime.Instance P n m C T (ε/2)} {s : Supply P T}
    {F : MarkedProvider n m g C L r} (hf : AbsoluteReadout h K s F)
    (hk : 1 ≤ K) (hj : budgetLog n m T ε ≤ L) : PreparedReadout hi K s F := by
  obtain ⟨room,size,ready⟩ := hf.stamped
  unfold PreparedReadout
  intro a
  refine ⟨room,size,?_⟩
  intro gaps hs hl hp u hu
  obtain ⟨hu',hB⟩ := ready gaps hs hl hp u hu
  refine ⟨hu',?_⟩
  intro mode f B
  have hi₀ : FinalTime.Instance P n m C gaps.sum ε := by rwa [hs]
  have hn : gaps.length ≤ 2^L := by
    rw [hl]
    exact (Nat.le_pow_clog (b:=2) (by decide) _).trans (Nat.pow_le_pow_right (by decide) size)
  exact B.prepared hi.electrons hi₀ (by rwa [hs]) (by omega) hn
    (Stamp.names_length hu) hu' (hB mode)

end Uniform.Clock

open Returns (outputLog outputLog_half)

/-- Both pictures and arbitrary strictly increasing output times, with
the initial and final passes, clock arithmetic and prefix guarantees. -/
theorem Returns.prepared (g C : ℕ) (hg : 1 ≤ g) :
    ∃ r : Overhead, ∀ {n m K : ℕ} {p : Parameters} {T ε : ℝ},
      ∀ hi : FinalTime.Instance p n m C T ε, 1 ≤ K →
      ∀ (s : Supply p T) (e : ∀ i, DyadicSample i ε),
        let h := halfSample (halfSample e)
        ∃ j, Stop (fun i => (h i).code) j ∧ j ≤ budgetLog n m T ε+5 ∧
        Startup.Produces n m K s h j ∧
        let L := gateLog n m K s h j
        L ≤ outputLog n m T ε K+6 ∧
        ∃ F : MarkedProvider n m g C L r, PreparedReadout hi K s F := by
  obtain ⟨r,w⟩ := Returns.absolute g C hg
  refine ⟨r,?_⟩
  intro n m K p T ε hi hk s e h
  obtain ⟨hi',h₁,h₂⟩ := Preparation.half_bounds hi
  obtain ⟨hi'',h₃,h₄⟩ := Preparation.half_bounds hi'
  obtain ⟨j,hj,hj',hl,F,hF⟩ := w hi' hk s (halfSample e)
  change gateLog n m K s h j ≤ outputLog n m T (ε/2) K + 5 at hl
  have := outputLog_half n m K T ε
  refine ⟨j,hj,by omega,Startup.configureCuts hi'' s h hj K,by omega,F,with_passes hF hk ?_⟩
  have h₅ := (readIndex_spec n m hi''.time hi''.accuracy s h hj).1
  unfold gateLog
  omega

end CoulombDynamics
