module

public import CoulombDynamics.Uniform.Stream.ClusterSeries

/-!
# Cost of the expanded clock, counted per active period

The clock's physical step lemmas pertain to the exact subroutines it
issued. The expansion below keeps each of those words at its original
position and adds only the disjoint marker wire.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Uniform.Clock.Cluster

open Execution Model Returns Returns.Streaming FinalTime.Builder

variable {n m g C L k R d : ℕ} {P : Parameters} {b : Picture}
  {E h a δ : ℝ} {r : Overhead}
  {D : Reader (Register n m g (r L))} {F : Body (Register n m g (r L))}
  {items : List (Item (L+7) d)} {l : Run n m g (r L)}

theorem active (hl : Ledger (r:=r) D F P b δ 0 0 items l)
    (hs : ∀ z ∈ l, Program.Printable (charge r L) z.gates)
    (hg : l.gaps = List.replicate k h) (hh : 0 < h)
    (ha : 0 ≤ a) (hd : 0 ≤ δ) (hR : R+1 ≤ n)
    (herr : k*δ + R*a*Returns.speed P n m g ≤ E) :
    let G := returnBound (overhead r L + 1) n m k P (k*h)
    let z := expand a R l
    RunSpec P b E (repeatBlock (cluster h a R) k) G z ∧
    (∀ i ∈ z, 1 ≤ i.gates.length ∧ Program.Printable (charge r L) i.gates) ∧
    Emit n k G (charge r L+10) z := by
  let N := volume n (gateBound (overhead r L) n m P h)
  have hn : n ≤ N := Nat.le_add_right _ _
  have hser : Series h a R (Active n m g (r L) N (charge r L)) k (expand a R l) := by
    apply series hg
    intro z hz
    have hz' : z.gap = h := (List.mem_replicate.mp
      (show z.gap ∈ List.replicate k h from hg ▸ List.mem_map_of_mem hz)).2
    refine ⟨hs _ hz,?_⟩
    have hx := hl.streams z hz
    unfold chargeOf at hx
    rw [hz'] at hx
    exact hx
  have hu : CleanReturns (recordCode m g) b P E (expand a R l) := by
    apply along (e:=0) hg hl.steps ha hd (by simpa using herr) []
    rw [Accurate,target_zero]
    exact Clean.nil _ _
  obtain ⟨hg',hpos,hcost⟩ := gates (a:=a) (r:=R) hg hl.gates
  refine ⟨⟨hg',hcost.trans (with_delays hh.le hR),hu,hu.reduced,hu.certified⟩,
    fun z hz => ⟨hpos z hz,all_sources hser (fun _ hq => hq.1) z hz⟩,?_⟩
  exact expand_groups hser (by omega) (by omega) (groups_volume hh.le hR)

end CoulombDynamics.Uniform.Clock.Cluster
