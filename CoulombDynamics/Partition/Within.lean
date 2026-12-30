module

public import CoulombDynamics.Partition.Visit

/-!
# Normalizing a streamed layer by the number of parent rows
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.Visit

open Workspace Workspace.Routing Execution CoulombDynamics.Uniform
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 640000

variable {D : Type} {s v t w n a b : ℕ} {p q : Procedure D} {l : Program D}

def within (x : Visit s (n*v) l) : Visit (s+v) (n*(s+v)) l :=
  x.lift (Nat.le_add_right ..) (Nat.mul_le_mul_left _ (Nat.le_add_left ..))

def layer (x : Visit s (n*s) p.program) (y : Visit t (n*t) q.program) (hn : 0 < n) :
    Visit (s+t+1) (n*(s+t+1)) (p.serial q).program :=
  (x.serial y).lift (by omega) (by rw [Nat.mul_succ,Nat.mul_add]; omega)

def frame (x : Visit s (n*s) p.program) (y : Visit t w q.program) (hn : 0 < n) :
    Visit (t+(2*s+2)) (n*(2*s+2)+w) (p.bracket q).program :=
  (x.bracket y).lift (by omega)
    (by rw [Nat.mul_add n (2*s),Nat.mul_left_comm n 2]; omega)

def post (y : Visit t w q.program) (x : Visit s (n*s) p.program) (hn : 0 < n) :
    Visit (t+(s+1)) (n*(s+1)+w) (q.serial p).program :=
  (y.serial x).lift (by omega) (by rw [Nat.mul_succ]; omega)

end CoulombDynamics.Partition.Visit
