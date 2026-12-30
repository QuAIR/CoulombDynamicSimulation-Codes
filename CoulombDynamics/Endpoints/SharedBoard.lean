module

public import CoulombDynamics.Uniform.Reading.BeforeCuts
public import CoulombDynamics.Uniform.Stream.ServiceCost

/-!
# Reusing one absolute-time controller on all compatible physical inputs
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Returns

open Execution Model CoulombDynamics.Uniform Uniform.Clock

open Streaming
open Workspace.Free (axisCost)
open Preparation

variable {n m g C J K L : ℕ} {r : Overhead} {x : Reading}
    {F : MarkedProvider n m g (2*C) J r}

def CommonReadout (hx : x.Possible n m C L)
    (K : ℕ) (F : MarkedProvider n m g (2*C) J r) : Prop :=
  let b := Reading.digits C L
  let P := x.model b
  let s := witness P (x.horizon b)
  let f := (s.sample (J+7)).prefactor
  let a := Nat.clog 2 K
  let v := Preparation.reserve (2*C) (portFee r)
  ∃ (room : 4*axisCost m + (4*J+25) ≤ charge r J) (size : a ≤ J),
  ∀ (mode : Picture) (u : List Stamp),
    let B : Board n m g (2*C) J a r := ⟨hx.instance_time.cutoff,room,size,mode,f.code,F⟩
    let hn := hx.instance_time.electrons
    let tape := B.serviceTape hn u
    ∀ (gaps : List ℝ), gaps.length = K → (∀ t ∈ gaps, 0 < t) →
      Stamp.Names (2*C) J a 0 gaps u →
    ∀ p ε, x.Matches n m C L p gaps.sum ε →
      let G := returnBound (2*v J) n m gaps.length p gaps.sum
      let l := B.stream hn u gaps
      B.Prepared hn P (Reading.tolerance L) gaps u ∧
      Navigation.Accounted B (Stamp.packetsFrom (2*C) J a Stamp.zero u) ∧
      l.word = Rotation.run tape ∧ RunSpec p mode ε gaps G l ∧
      ∀ z, Edits (FinalTime.operationError v J) l z → RunSpec p mode ε gaps G z

theorem common_readout (hx : x.Possible n m C L) (hk : 1 ≤ K)
    (hJ : outputLog n m (x.horizon (Reading.digits C L)) (Reading.tolerance L/2/2/2) K ≤ J)
    (hF : Valid (x.model (Reading.digits C L)) (x.horizon (Reading.digits C L))
      (Reading.tolerance L/2/2/2/K/3) F.base) :
    CommonReadout hx K F := by
  obtain ⟨hi,_,_⟩ := Preparation.half_bounds hx.instance_horizon
  obtain ⟨hj,size,_,room⟩ := room_at r hi hJ
  unfold CommonReadout
  intro b P s f a v
  refine ⟨room,size,?_⟩
  intro mode u B hn tape gaps hl hp hu p ε h
  obtain ⟨_,_,hprep⟩ := earlier h.at_duration hk h.horizon.1 hJ hF
  have done : B.Prepared hn P (Reading.tolerance L) gaps u :=
    (hprep gaps rfl hl hp u hu).2 mode
  have hmin : 1 ≤ J := (show 1 ≤ 4 by decide).trans ((budgetLog_min _ _ _ _).trans hj)
  refine ⟨done,Navigation.on_returns hmin done,?_⟩
  obtain ⟨_,_,_,_,_,hw,_,h₁,h₂⟩ := done
  have hk' : 1 ≤ gaps.length := by omega
  exact ⟨hw,h.run hp hk' (v J) h₁,fun z hz => h.run hp hk' (v J) (h₂ z hz)⟩

end CoulombDynamics.Returns
