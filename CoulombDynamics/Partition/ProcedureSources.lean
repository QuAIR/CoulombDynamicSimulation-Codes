module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Execution.Source
public import CoulombDynamics.Partition.Visit

/-!
# Tracing reversible constructions to their native one- and two-wire instructions
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.Procedure

open Workspace Workspace.Routing Execution CoulombDynamics.Uniform
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 640000

variable {D X W I O : Type} {p q : Procedure D} {a b c d : Program D}

def Sourced (p : Procedure D) := Program.Sourced p.program

namespace Sourced

theorem nil (D : Type) : (Procedure.nil D).Sourced := Program.Sourced.nil

theorem quick (ha : Program.Sourced a) : (Procedure.quick a).Sourced :=
  ha.onWires _

theorem serial (hp : p.Sourced) (hq : q.Sourced) : (p.serial q).Sourced :=
  (Program.Sourced.onWires hp _).append (Program.Sourced.onWires hq _)

theorem reverse (hp : p.Sourced) : p.reverse.Sourced := Program.Sourced.inverse hp

theorem place (hp : p.Sourced) (e : D ↪ W) : (Procedure.place e p).Sourced :=
  Program.Sourced.onWires hp _

theorem allocate [Fintype X] [Address X] [DecidableEq X] {p : Procedure (D ⊕ X)} (hp : p.Sourced) :
    p.allocate.Sourced := Program.Sourced.onWires hp _

theorem bracket (hp : p.Sourced) (hq : q.Sourced) : (p.bracket q).Sourced :=
  ((Program.Sourced.onWires hp _).append (Program.Sourced.onWires hq _)).append
    (Program.Sourced.onWires hp _).inverse

theorem finish (hp : p.Sourced) (ha : Program.Sourced a) : (p.finish a).Sourced :=
  Program.Sourced.append hp (ha.onWires _).inverse

theorem recovery (ha : Program.Sourced a) (hb : Program.Sourced b) (hc : Program.Sourced c)
    (hd : Program.Sourced d) (hp : p.Sourced) (hq : q.Sourced) :
    (Procedure.recovery a b c d p q).Sourced :=
  ((((((quick ha).serial hp).serial (quick hb)).serial hq.reverse).serial (quick hc)).serial hp).finish hd

theorem readInto [Fintype I] [DecidableEq I] [Fintype O] [Address O] [DecidableEq O]
    (p : Network I O) (f : (I ⊕ O) ↪ D) : (Procedure.readInto p f).Sourced :=
  (Program.Sourced.compile _).onWires _

end Sourced

end CoulombDynamics.Partition.Procedure
