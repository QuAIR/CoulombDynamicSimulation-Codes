module

public import CoulombDynamics.Returns.Streaming.Decorate
public import CoulombDynamics.Uniform.Stream.ReturnTimes

/-!
# Rendering while visiting the measured stream of all cuts
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Returns.Streaming

open Execution Fermion Model FinalTime.Builder

open CoulombDynamics.Frame CoulombDynamics.Uniform CoulombDynamics.Uniform.Rotation
open Stream.Cursor

variable {a w n m g c L K : ℕ} {W : Type} {P : Parameters} {T ε G : ℝ}
  {r s : Overhead} {b : Picture} {gaps : List ℝ} {l k : Run n m g w}

/-- A single timed traversal emits every local rotation and every marker.
The exact and dyadic interpretations differ only in the callback. -/
def Synchronized (a c : ℕ) (l k : Timeline W) (v d bits : ℕ) (work : ℝ) : Prop :=
  ∃ (t : List (Option (Source W))) (x : Walk v d d t) (y : Walk v d d (marked l)),
    x.code.map (Option.map interpret) = y.code ∧
    (∀ i ∈ t, Allowed c i) ∧ t.map (Option.map (finiteGate a)) = marked k ∧
    x.Account bits work ∧ y.Account bits work ∧
    (x.map (Option.map (finiteGate a))).Account bits work ∧
    ∀ z, (dispatch (Walk.radix v d) (x.code.map (Option.map (finiteGate a))) z).bank =
      (dispatch (Walk.radix v d) y.code z).bank

def Rendering (P : Parameters) (K : ℕ) (T : ℝ) (r s : Overhead)
    (L a c : ℕ) (l k : Run n m g w) : Prop :=
  let d := delimiterRate s
  let G := returnBound (r L) n m K P T
  Synchronized a c l k (volume (K*n) G) (d L) (stackPrice r d L)
    (returnBound (Walk.price r d L) n m K P T)

theorem Reserved.render (h : Reserved P b ε (unitError a) c l)
    (hr : RunSpec P b ε gaps G l) (ht : Traffic P K T r s L l) :
    ∃ k : Run n m g w, Rendering P K T r s L (a+1) c l k ∧
      Encoded (a+1) c k ∧ Edits (unitError (a+1)) l k ∧
      RunSpec P b ε gaps G k ∧
      ∀ u, Edits (unitError (a+1)) k u → RunSpec P b ε gaps G u := by
  obtain ⟨y,hy⟩ := ht.2
  have hh := choose_symbol h.1
  rw [← y.emit] at hh
  obtain ⟨t,he,hs⟩ := Stream.decorate y.code hh
  have htb := y.bound
  rw [← he,Stream.bound_map_iff] at htb
  have he' : t.emit.map (Option.map interpret) = marked l := by
    rw [← Stream.emit_map,he,y.emit]
  obtain ⟨k,hk,hen,hed⟩ := render_marked (a+1) he' hs
  have h₂ : unitError (a+1) + unitError (a+1) ≤ unitError a := by
    rw [unitError,unitError,pow_succ]
    field_simp
    linarith
  have h₁ := (le_add_of_nonneg_right (unitError_pos _).le).trans h₂
  refine ⟨k,?_,hen,hed,h.correct hr (hed.mono h₁),
    fun _ hu => h.correct hr ((hed.trans hu).mono h₂)⟩
  let v := volume (K*n) (returnBound (r L) n m K P T)
  let d := delimiterRate s
  let x : Walk v (d L) (d L) t.emit := ⟨t,rfl,htb⟩
  have hx := (Walk.account_iff (x:=x) (y:=y) (g:=Option.map interpret) he).mpr hy
  let f := Option.map (finiteGate (W:=Register n m g w) (a+1))
  refine ⟨t.emit,x,y,he,hs,hk,hx,hy,
    (Walk.account_iff (x:=x) (y:=x.map f) (g:=f) rfl).mp hx,?_⟩
  intro z
  rw [← he,dispatch_map,dispatch_map]
  rfl

end CoulombDynamics.Returns.Streaming
