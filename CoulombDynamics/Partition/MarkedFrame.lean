module

public import CoulombDynamics.Partition.MarkedPlan
public import CoulombDynamics.Uniform.Stream.Tagged

/-!
# Labels for the exact placements of all one-level constructors
-/

@[expose] public section
noncomputable section

namespace CoulombDynamics.Partition.Macro

open Execution CoulombDynamics.Uniform

variable {D X Y : Type} {w m n : ℕ} {p q : Part D}

def Panel.localBlock {s : Stream (Gate D)} (t : Marked w s) (f : D → ℕ) :
    Panel w (.block (s.map (stamp f))) :=
  .block (by rw [Note.map_move,t.decode]) (t.port.map (Note.move f))

structure MarkedPart (w : ℕ) (p : Part D) where
  panel : ∀ f o, Panel w (p.assemble f o)

namespace MarkedPart

def raw {s : Stream (Gate D)} (x : Marked w s) : MarkedPart w (Part.raw s) :=
  ⟨fun f _ => Panel.localBlock x f⟩

def atom {s : Stream (Gate (D ⊕ X))} (u : X ≃ Fin m) (x : Marked w s) :
    MarkedPart w (Part.atom u s) :=
  ⟨fun f o => Panel.localBlock x (side f o u)⟩

def fromVisit {a b : ℕ} {v : Procedure D} (x : Visit a b v.program) (u : Address v.Aux)
    (y : Marked w x.code) :
    MarkedPart w (localPart x u) :=
  ⟨fun _ _ => Panel.localBlock y _⟩

def serial (x : MarkedPart w p) (y : MarkedPart w q) : MarkedPart w (p.serial q) :=
  ⟨fun f o => (x.panel f o).append (y.panel f (o+p.need))⟩

def reverse (x : MarkedPart w p) : MarkedPart w p.reverse :=
  ⟨fun f o => (x.panel f o).flip⟩

def bracket (x : MarkedPart w p) (y : MarkedPart w q) : MarkedPart w (p.bracket q) :=
  ⟨fun f o =>
    let a := x.panel f o
    (a.append (y.panel f (o+p.need))).append a.flip⟩

def finish {t : Stream (Gate D)} (x : MarkedPart w p) (y : Marked w t) :
    MarkedPart w (p.finish t) :=
  ⟨fun f o => (x.panel f o).append (Panel.localBlock y f).flip⟩

def allocate {p : Part (D ⊕ X)} (x : MarkedPart w p) (u : X ≃ Fin m) :
    MarkedPart w (p.allocate u) :=
  ⟨fun f o => x.panel (side f o u) (o+m)⟩

def recovery {a b c d : Stream (Gate D)}
    (xa : Marked w a) (xb : Marked w b) (xc : Marked w c) (xd : Marked w d)
    (x : MarkedPart w p) (y : MarkedPart w q) :
    MarkedPart w (Part.recovery a b c d p q) :=
  ((((((raw xa).serial x).serial (raw xb)).serial y.reverse).serial (raw xc)).serial x).finish xd

def send {p : Part (D ⊕ (X ⊕ Y))} {s : Stream (Gate (D ⊕ (X ⊕ Y)))}
    (u : X ≃ Fin m) (v : Y ≃ Fin n) (warm R size : ℕ)
    (x : MarkedPart w p) (y : Marked w s) :
    MarkedPart w (Part.send u v warm R size p s) where
  panel f o :=
    let g := side f o (join u v)
    let a := o+(m+n)
    let l := x.panel g a
    let c := Panel.call w ⟨warm,R,o+m,a+p.need⟩
    (l.append (c.append (Panel.localBlock y g))).append l.flip

end MarkedPart
end CoulombDynamics.Partition.Macro
