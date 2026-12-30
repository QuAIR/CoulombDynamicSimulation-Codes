module

public import CoulombDynamics.Returns.Streaming.ClusterSize

/-!
# Accumulated accuracy and traversal for clustered outputs
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Returns.Streaming

open Execution Fermion Model FinalTime.Builder

open CoulombDynamics.Uniform

variable {n m g w k r N c : ℕ} {a h : ℝ} {l : Run n m g (w+1)}
  {Y : DataProgram n m g w → Prop}

variable {B : ℕ} {P : Parameters} {b : Picture} {T δ E : ℝ}

theorem Pieces.cluster (hs : Pieces P n m g b T δ w B c)
    (hh : 0 < h) (ht : k*h ≤ T) (ha : 0 ≤ a) (hd : 0 ≤ δ)
    (herr : k*δ + r*a*speed P n m g ≤ E) (hr : r+1 ≤ n) :
    let G := returnBound (B+1) n m k P (k*h)
    ∃ l : Run n m g (w+1), RunSpec P b E (repeatBlock (cluster h a r) k) G l ∧
      (∀ z ∈ l, 1 ≤ z.gates.length ∧ Program.Printable c z.gates) ∧
      Emit n k G (c+10) l := by
  let N := volume n (gateBound B n m P h)
  let Y := Active n m g w N c
  have hv (u : ℝ) (hu : 0 ≤ u) (hT : u+h ≤ T) :
      ∃ q : DataProgram n m g w, Clean (legal n m g (Fin w)) Alternating q (step b P u h) δ ∧
        (q.length:ℝ) ≤ gateBound B n m P h ∧ Y q := hs u h hu hh hT
  obtain ⟨u,hgroup,hl,hpos,hc,hal⟩ := build_series (Y:=Y) (t:=0) (e:=0) (k:=k) (r:=r)
    (E:=E) hv le_rfl hh (by simpa) ha hd (by simpa)
  have hu : CleanReturns (recordCode m g) b P E u := by
    apply hal []
    rw [Accurate,target_zero]
    exact Clean.nil _ _
  have hn : n ≤ N := Nat.le_add_right _ _
  refine ⟨u,⟨hl,hc.trans (with_delays hh.le hr),hu,hu.reduced,hu.certified⟩,
    fun z hz => ⟨hpos z hz,all_sources hgroup (fun _ hq => hq.1) z hz⟩,?_⟩
  exact expand_groups hgroup (by omega) (by omega) (groups_volume hh.le hr)

end CoulombDynamics.Returns.Streaming
