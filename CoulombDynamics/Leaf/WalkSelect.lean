module

public import CoulombDynamics.Leaf.WalkGap
public import CoulombDynamics.Leaf.TraceSelect

/-!
# Binary choices and individual transfer slots

Each selector multiplies by the completed-copy gain or by zero.
The collision is the sole operation that writes a transfer slot.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator

open CoulombDynamics.Model CoulombDynamics.Frame
open scoped Classical


namespace Walk
open Slots

variable {α σ V β γ : Type*} {n m g s k l : ℕ} {pack : Label n σ → V} {t : Finset V}
  [Fintype β] [Fintype γ] {L : Lookup α pack t} {U W : Walk m α} {a b : ℝ}
  {X Y : Op n m g} {B : Scaled (Config n m g) β a X} {R T : Set ℕ}
  {A : Reel m → β}

def pay (P n i : ℕ) : ℝ := if fresh n P i then gain P n else 0

variable [Nonempty γ] {Z : γ → Op n m g} {F : ∀ i, Scaled (Config n m g) β a (Z i)}

theorem Realizes.select {j : γ} (h : Realizes L W (F j) A R s k) :
    Realizes L (W.times (Fintype.card γ)) (Scaled.select F)
      (fun r => (j,A r)) R s k :=
  h.adjust (fun _ _ p => p.times (Fintype.card γ)) (fun _ g => g.select)

theorem Realizes.binary [Nonempty β] [DecidableEq β] {j P : ℕ}
    (e : γ ≃ Fin j) (hj : 0 < j) (hp : j ≤ P) (i : Fin P)
    (h : Realizes L W (F (e.symm (digit hj i.val))) A R s k) :
    Realizes L (W.times (pay P j i.val)) (Scaled.binarySelect F e hj hp)
      (fun r => (i,A r)) R s k := by
  apply h.adjust
  intro x y v u p _ ht
  rw [pay]
  split
  next hi => exact ht.binary e hj hp hi
  next hi =>
    apply (Scaled.Trace.binary_unused F e hj hp x (A v) hi _).congr
    simp

def hit (s : ℕ) (p : Parameters) (κ w : ℝ) (on : Bool) (z : α → Marker)
    (e : α × α) (i : ℕ) : Walk m α := fun x r =>
  let a := localEvent s p κ w on z e x (r i)
  ⟨a.data,Function.update r i a.address,a.polar⟩

variable (p : Parameters) (S : Charges σ) {κ w : ℝ} (hm : 1 ≤ m)
  (hs : 8 ≤ s) {e : α × α} (he : L.available e) (i : ℕ)

include hm hs he

theorem hit_window (hκ : 4 ≤ κ*p.side^2) (hw : 1 ≤ w) :
    Realizes L (hit s p κ w true (L.marker S) e i)
      (windowCollision (g:=g) p S hκ hm hw (L.edge e)) (fun r => r i) {i} s 1 := by
  intro x r
  obtain ⟨ht,hr⟩ := L.project_event s p S κ w true he x (r i)
  simp only [hit,ht,Lookup.project,Function.update_self]
  exact ⟨_,hr,rfl,fun j hj => Function.update_of_ne hj _ _,event_window p S hκ hm hs hw _ _ _⟩

theorem hit_bare :
    Realizes L (hit s p 0 0 false (L.marker S) e i)
      (bareCollision (g:=g) p S hm (L.edge e)) (fun r => r i) {i} s 1 := by
  intro x r
  obtain ⟨ht,hr⟩ := L.project_event s p S 0 0 false he x (r i)
  simp only [hit,ht,Lookup.project,Function.update_self]
  exact ⟨_,hr,rfl,fun j hj => Function.update_of_ne hj _ _,event_bare p S hm hs _ _ _⟩

end Walk
end CoulombDynamics.Leaf
