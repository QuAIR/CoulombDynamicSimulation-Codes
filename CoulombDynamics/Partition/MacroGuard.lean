module

public import CoulombDynamics.Partition.MacroCall

/-!
# Bounds for every numerical call descriptor in a frame

The call budget counts only recursive destinations. A single dispatch
takes one branch and can reach at most one of them.
-/

@[expose] public section
noncomputable section

namespace CoulombDynamics.Partition.Macro

open Execution CoulombDynamics.Uniform

namespace Plan

def Guard (P : Job → Prop) : Plan → Prop
  | .block _ => True
  | .call j _ => P j
  | .append a b => a.Guard P ∧ b.Guard P

def nodes : Plan → ℕ
  | .block _ | .call .. => 1
  | .append a b => a.nodes + b.nodes + 1

variable {P Q : Job → Prop} {a : Plan}

theorem Guard.mono (ha : a.Guard P) (h : ∀ j, P j → Q j) : a.Guard Q := by
  induction a with
  | block => trivial
  | call j _ => exact h j ha
  | append x y hx hy => exact ⟨hx ha.1,hy ha.2⟩

theorem Guard.flip (ha : a.Guard P) : a.flip.Guard P := by
  induction a with
  | block => trivial
  | call => exact ha
  | append x y hx hy => exact ⟨hy ha.2,hx ha.1⟩

theorem Guard.orient (ha : a.Guard P) (b : Bool) : (a.orient b).Guard P := by
  cases b
  · exact ha
  exact ha.flip

@[simp] theorem nodes_flip (a : Plan) : a.flip.nodes = a.nodes := by
  induction a with
  | block | call => rfl
  | append x y hx hy => rw [flip,nodes,nodes,hx,hy,Nat.add_comm y.nodes]

@[simp] theorem nodes_orient (b : Bool) (a : Plan) : (a.orient b).nodes = a.nodes := by
  cases b <;> simp [orient]

end Plan

namespace Part

variable {D X Y : Type} {m n : ℕ} {P : Job → Prop} {z : Job → ℕ} {p q : Part D}

/-- The child subinterval is contained in the enclosing scratch interval. -/
def Guard (P : Job → Prop) (z : Job → ℕ) (p : Part D) : Prop :=
  ∀ f o, (p.assemble f o).Guard (fun j => P j ∧ o ≤ j.data ∧ j.scratch + z j ≤ o+p.need)

namespace Guard

theorem atom (P : Job → Prop) (z : Job → ℕ) (u : X ≃ Fin m) (x : Stream (Gate (D ⊕ X))) :
    Guard P z (Part.atom u x) := fun _ _ => True.intro

theorem raw (P : Job → Prop) (z : Job → ℕ) (x : Stream (Gate D)) :
    Guard P z (Part.raw x) := fun _ _ => True.intro

theorem serial (hp : Guard P z p) (hq : Guard P z q) : Guard P z (p.serial q) := by
  intro f o
  simp only [Part.serial,Plan.Guard]
  refine ⟨(hp f o).mono ?_,(hq f (o+p.need)).mono ?_⟩
  · rintro j ⟨h,a,b⟩
    exact ⟨h,a,by omega⟩
  rintro j ⟨h,a,b⟩
  exact ⟨h,by omega,by omega⟩

theorem bracket (hp : Guard P z p) (hq : Guard P z q) : Guard P z (p.bracket q) := by
  intro f o
  have h := hp.serial hq f o
  exact ⟨h,h.1.flip⟩

theorem reverse (hp : Guard P z p) : Guard P z p.reverse :=
  fun f o => (hp f o).flip

theorem finish (hp : Guard P z p) (s : Stream (Gate D)) : Guard P z (p.finish s) :=
  fun f o => ⟨hp f o,True.intro⟩

theorem allocate {a : Part (D ⊕ X)} (ha : Guard P z a) (u : X ≃ Fin m) :
    Guard P z (a.allocate u) := by
  intro f o
  simp only [Part.allocate]
  refine (ha (side f o u) (o+m)).mono ?_
  rintro j ⟨h,b,c⟩
  exact ⟨h,by omega,by omega⟩

theorem recovery (hp : Guard P z p) (hq : Guard P z q) (a b c d : Stream (Gate D)) :
    Guard P z (Part.recovery a b c d p q) :=
  ((((((raw P z a).serial hp).serial (raw P z b)).serial hq.reverse).serial
    (raw P z c)).serial hp).finish d

theorem send {load : Part (D ⊕ (X ⊕ Y))} (h : Guard P z load)
    (u : X ≃ Fin m) (v : Y ≃ Fin n) (warm R size : ℕ)
    (phase : Stream (Gate (D ⊕ (X ⊕ Y))))
    (hu : ∀ a o, a+n ≤ o → P ⟨warm,R,a,o⟩)
    (hz : ∀ a o, z ⟨warm,R,a,o⟩ = size) :
    Guard P z (Part.send u v warm R size load phase) := by
  intro f o
  let g := side f o (join u v)
  let k := o+(m+n)
  have hl : (load.assemble g k).Guard
      (fun j => P j ∧ o ≤ j.data ∧ j.scratch + z j ≤ o + (m+n+(load.need+(size+0)))) := by
    refine (h g k).mono ?_
    rintro j ⟨a,b,c⟩
    unfold k at b c
    exact ⟨a,by omega,by omega⟩
  refine ⟨⟨hl,⟨?_,True.intro⟩⟩,hl.flip⟩
  simp only [Plan.Guard,Part.send,hz]
  exact ⟨hu _ _ (by omega),by omega,by omega⟩

end Guard
end Part
end CoulombDynamics.Partition.Macro
