module

public import CoulombDynamics.Uniform.Rotation.Denote
public import CoulombDynamics.Uniform.Stream.Relabel

/-!
# The source stream and its two synchronized interpretations
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Uniform.Rotation

open Execution Model Matrix CoulombDynamics.Partition

open CoulombDynamics.Frame Stream.Cursor

variable {W : Type} {n b w r bits : ℕ} {work : ℝ} {q : Program W}
    {s : List (Source W)}

/-- Exact and finite dispatch start at the same node and return the
same cursor. The display of a list in a type records the trace of the
producer. It is not an input to the dispatch function. -/
def Synchronized (q : Program W) (s : List (Source W)) (n r bits : ℕ) (work : ℝ) : Prop :=
  ∃ (x : Walk n r r s) (y : Walk n r r q), x.code.map interpret = y.code ∧
    x.Account bits work ∧ y.Account bits work ∧
    ∀ b, (x.map (finiteGate b)).Account bits work ∧
      ∀ z, (dispatch (Walk.radix n r) (x.code.map (finiteGate b)) z).bank =
        (dispatch (Walk.radix n r) y.code z).bank

theorem synchronized (hp : Program.Printable w q) (hx : Walk.Streamed q n r bits work) :
    ∃ s : List (Source W), s.map interpret = q ∧ (∀ i ∈ s, Admitted w i) ∧
      Synchronized q s n r bits work := by
  obtain ⟨y,hy⟩ := hx
  have he : ∀ g ∈ y.code.emit, ∃ t : Source W, interpret t = g ∧ Admitted w t := by
    rw [y.emit]
    exact fun g hg => describe_gate (hp g hg)
  obtain ⟨t,ht,ht'⟩ := Stream.decorate y.code he
  have htb := y.bound
  rw [← ht,Stream.bound_map_iff] at htb
  let x : Walk n r r t.emit := ⟨t,rfl,htb⟩
  have ha : x.Account bits work :=
    (Walk.account_iff (x:=x) (y:=y) (g:=interpret) ht).mpr hy
  refine ⟨t.emit,by rw [← Stream.emit_map,ht,y.emit],ht',x,y,ht,ha,hy,?_⟩
  intro b
  refine ⟨(Walk.account_iff (x:=x) (y:=x.map (finiteGate b)) (g:=finiteGate b) rfl).mp ha,?_⟩
  intro z
  rw [← ht,dispatch_map,dispatch_map]
  rfl

theorem Synchronized.trace (h : Synchronized q s n r bits work) :
    ∃ (x : Walk n r r s) (y : Walk n r r q), x.Account bits work ∧
      y.events = x.events.map (Dispatch.map interpret) ∧
      ∀ b, (x.map (finiteGate b)).events = x.events.map (Dispatch.map (finiteGate b)) := by
  obtain ⟨x,y,e,hx,_⟩ := h
  exact ⟨x,y,hx,Walk.event_log e,fun b => reports_map _ _ _ _ _⟩

end CoulombDynamics.Uniform.Rotation
