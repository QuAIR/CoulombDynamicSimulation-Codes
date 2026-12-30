module

public import CoulombDynamics.Leaf.Impulse

/-!
# A physical collision using only a local cache

The canonical endpoint test uses the original electronic ordinal.
Every other ingredient is read from the two cached positions. The
projected state is exact, including on zero-amplitude branches.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Model CoulombDynamics.Frame
open scoped Classical

variable {α σ V : Type*} {n m g : ℕ} {pack : Label n σ → V} {s : Finset V}

structure Marker where
  electron : Bool
  ordinal : ℕ
  charge : ℝ
  location : Fin 3 → ℝ

def Marker.ofLabel (S : Charges σ) : Label n σ → Marker
  | .inl i => ⟨true,i.val,1,0⟩
  | .inr a => ⟨false,0,-S.value a,S.position a⟩

def Marker.allowed (x y : Marker) := x.electron ∧ (y.electron → x.ordinal < y.ordinal)

def Marker.geometry (z : α → Marker) (x : α → Lattice) (e : α × α) : Geometry :=
  ⟨(z e.2).electron,x e.1,x e.2⟩

def localEvent (b : ℕ) (p : Parameters) (κ w : ℝ) (on : Bool)
    (z : α → Marker) (e : α × α) (x : α → Lattice) (t : TransferCoins m) :
    Answer (α → Lattice) (TransferCoins m) :=
  if (z e.1).allowed (z e.2) then
    let a := (Marker.geometry z x e).impact κ w ((p.side*w)^2) on
      (Polar.flux b p.side⁻¹ (z e.2).charge (z e.2).location) t
    ⟨displace x e (z e.2).electron a.shift,(t.1,a.index),a.polar⟩
  else ⟨x,t,Polar.scalar 0⟩

namespace Lookup

variable (L : Lookup α pack s)

def project {β : Type*} (y : Answer (Config n m g) β) : Answer (α → Lattice) β :=
  ⟨L.velocity y.data,y.address,y.polar⟩

def marker (S : Charges σ) (i : α) : Marker :=
  if L.selected i then Marker.ofLabel S (L.read i) else ⟨false,0,0,0⟩

def edge (e : α × α) : Edge n σ := (L.read e.1,L.read e.2)

def available (e : α × α) := L.selected e.1 ∧ L.selected e.2

theorem project_event (b : ℕ) (p : Parameters) (S : Charges σ) (κ w : ℝ) (on : Bool)
    {e : α × α} (he : L.available e) (x : Config n m g) (t : TransferCoins m) :
    let y := event b p S κ w on (L.edge e) x t
    localEvent b p κ w on (L.marker S) e (L.velocity x) t = L.project y ∧
      Respects pack s x y.data := by
  dsimp only [edge]
  unfold localEvent
  have h₁ := he.1
  have h₂ := he.2
  have hs := h₁.2
  have ht := h₂.2
  simp only [Marker.geometry,marker,ite_eq_left h₁,ite_eq_left h₂]
  cases ha : L.read e.1 with
  | inr a =>
    cases hb : L.read e.2 <;>
      simp only [Marker.ofLabel,Marker.allowed,Bool.false_eq_true,false_and,ite_false,event] <;>
      exact ⟨rfl,Respects.refl _ _ _⟩
  | inl i =>
    rw [ha] at hs
    rw [L.velocity_electron x h₁ ha]
    cases hb : L.read e.2 with
    | inl j =>
      rw [hb] at ht
      rw [L.velocity_electron x h₂ hb]
      by_cases hij : i < j
      · have hv := Geometry.electron_moves κ w ((p.side*w)^2) on
          (Polar.flux b p.side⁻¹ 1 0) x i j hij.ne t
        have hm := L.velocity_moves hv
        rw [show (electronKick i j).delta = (fun v => kick i v - kick j v) by rfl,
          L.pull_sub,L.pull_kick h₁ ha,L.pull_kick h₂ hb] at hm
        have ho : (Marker.ofLabel S (.inl i)).allowed (Marker.ofLabel S (.inl j)) :=
          ⟨rfl,fun _ => hij⟩
        rw [ite_eq_left ho]
        simp only [event,ite_eq_left hij]
        constructor
        · exact congrArg (fun u => Answer.mk u _ _) hm.symm
        · apply Respects.of_moves hv
          intro a h
          have hne : a ≠ i := fun h' => h (h'.symm ▸ hs)
          have hne' : a ≠ j := fun h' => h (h'.symm ▸ ht)
          simp [electronKick,kick,hne,hne']
      · have ho : ¬(Marker.ofLabel S (.inl i)).allowed (Marker.ofLabel S (.inl j)) :=
          fun h => hij (h.2 rfl)
        rw [ite_eq_right ho]
        simp only [event,ite_eq_right hij]
        exact ⟨rfl,Respects.refl _ _ _⟩
    | inr a =>
      rw [L.velocity_source x hb]
      have hv := Geometry.source_moves κ w ((p.side*w)^2) on
        (Polar.flux b p.side⁻¹ (-S.value a) (S.position a)) x i t
      have hm := L.velocity_moves hv
      rw [show (sourceKick i).delta = kick i by rfl,L.pull_kick h₁ ha] at hm
      have ho : (Marker.ofLabel S (.inl i)).allowed (Marker.ofLabel (n:=n) S (.inr a)) :=
        ⟨rfl,fun h => False.elim (Bool.false_ne_true h)⟩
      rw [ite_eq_left ho]
      constructor
      · simp only [event,project,displace,Marker.ofLabel,Bool.false_eq_true,ite_false,sub_zero]
        exact congrArg (fun u => Answer.mk u _ _) hm.symm
      · apply Respects.of_moves hv
        intro k h
        have hne : k ≠ i := fun h' => h (h'.symm ▸ hs)
        simp [sourceKick,kick,hne]

end Lookup
end CoulombDynamics.Leaf
