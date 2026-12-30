module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Execution.PrintableGates
public import CoulombDynamics.Partition.FastOutput
public import CoulombDynamics.Partition.Visit

/-!
# Keeping pulse descriptions through reversible procedure combinators
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.Procedure

open Workspace Workspace.Routing Execution CoulombDynamics.Uniform
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 640000

variable {D X W I O : Type} {p q : Procedure D} {a b c d : Program D}

def Printable (z : ℕ) (p : Procedure D) := Program.Printable z p.program

variable {z : ℕ}

namespace Printable

theorem mono {u : ℕ} (hp : p.Printable u) (hu : u ≤ z) : p.Printable z :=
  Program.Printable.mono hp hu

theorem nil (D : Type) : (Procedure.nil D).Printable z := Program.Printable.nil

theorem quick (ha : Program.Printable z a) : (Procedure.quick a).Printable z :=
  ha.onWires _

theorem serial (hp : p.Printable z) (hq : q.Printable z) : (p.serial q).Printable z :=
  (Program.Printable.onWires hp _).append (Program.Printable.onWires hq _)

theorem reverse (hp : p.Printable z) : p.reverse.Printable z := Program.Printable.inverse hp

theorem place (hp : p.Printable z) (e : D ↪ W) : (Procedure.place e p).Printable z :=
  Program.Printable.onWires hp _

theorem allocate [Fintype X] [Address X] [DecidableEq X] {p : Procedure (D ⊕ X)} (hp : p.Printable z) :
    p.allocate.Printable z := Program.Printable.onWires hp _

theorem bracket (hp : p.Printable z) (hq : q.Printable z) : (p.bracket q).Printable z :=
  ((Program.Printable.onWires hp _).append (Program.Printable.onWires hq _)).append
    (Program.Printable.onWires hp _).inverse

theorem finish (hp : p.Printable z) (ha : Program.Printable z a) : (p.finish a).Printable z :=
  Program.Printable.append hp (ha.onWires _).inverse

theorem recovery (ha : Program.Printable z a) (hb : Program.Printable z b) (hc : Program.Printable z c)
    (hd : Program.Printable z d) (hp : p.Printable z) (hq : q.Printable z) :
    (Procedure.recovery a b c d p q).Printable z :=
  ((((((quick ha).serial hp).serial (quick hb)).serial hq.reverse).serial (quick hc)).serial hp).finish hd

theorem readInto [Fintype I] [DecidableEq I] [Fintype O] [Address O] [DecidableEq O]
    (p : Network I O) (f : (I ⊕ O) ↪ D) (hz : 1 ≤ z) : (Procedure.readInto p f).Printable z :=
  ((Parallel.clean_printable p).mono hz).compile.onWires _

end Printable

end CoulombDynamics.Partition.Procedure
