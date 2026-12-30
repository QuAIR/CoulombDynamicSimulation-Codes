module

public import CoulombDynamics.Uniform.Stream.ClusterCeiling

/-!
# A single labelled provider for the clustered comparison family
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Uniform.Clock

open Execution Model Returns Returns.Streaming Returns.Example

variable {s C g : ℕ} {P : Parameters} {ε : ℝ} {r : Overhead}

def Clustered (P : Parameters) (s : ℕ) (ε : ℝ)
    (F : MarkedProvider (s^6) (s^11) g C (clusterLog s ε) r) : Prop := ClusteredAt P s ε F

theorem clustered_by (hs : 2 ≤ s) (hp : P.side = (s:ℝ)^2)
    (ha : P.Admissible (s^6) C) (he : 0 < ε) (he' : ε < 1/2)
    (hclose : constant C/(s:ℝ)^6 ≤ ε/4)
    {F : MarkedProvider (s^6) (s^11) g C (clusterLog s ε) r}
    (hF : Valid P 1 (ε/2/(↑(s^12:ℕ):ℝ)/3) F.base) : Clustered P s ε F :=
  clustered_by_le (F:=F) hs hp ha he he' hclose le_rfl hF

theorem Clustered.separated
    {F : MarkedProvider (s^6) (s^11) g C (clusterLog s ε) r}
    (h : Clustered P s ε F) (hs : 2 ≤ s) (hp : P.side = (s:ℝ)^2)
    (mode : Picture) : Separated P s g mode ε r :=
  ClusteredAt.separated (F:=F) h hs hp mode

theorem separated_by (hs : 2 ≤ s) (hp : P.side = (s:ℝ)^2)
    (ha : P.Admissible (s^6) C) (he : 0 < ε) (he' : ε < 1/2)
    (hclose : constant C/(s:ℝ)^6 ≤ ε/4)
    {F : MarkedProvider (s^6) (s^11) g C (clusterLog s ε) r}
    (hF : Valid P 1 (ε/2/(↑(s^12:ℕ):ℝ)/3) F.base)
    (mode : Picture) : Separated P s g mode ε r :=
  (clustered_by (F:=F) hs hp ha he he' hclose hF).separated hs hp mode

end CoulombDynamics.Uniform.Clock
