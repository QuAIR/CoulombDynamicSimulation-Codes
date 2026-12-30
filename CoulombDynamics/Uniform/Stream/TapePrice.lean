module

public import CoulombDynamics.Uniform.Stream.TapePort

/-!
# Polynomial bounds for the renderer stack and arithmetic actions

The stack estimate counts signed numerators and unsigned denominators.
An action is one operation of the rational postorder interpreter.
The operation count does not treat an action as a single bit operation.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Uniform.Rotation.Interpreter

open Execution Overhead Formula FinalTime

variable {b w L : ℕ} {f : Formula} {k : ℕ}

def cellBits (x : Fraction) :=
  Nat.clog 2 (x.num.natAbs+1)+1 + Nat.clog 2 (x.den+1)

def storage (t : List Fraction) := (t.map cellBits).sum

theorem cellBits_le {x : Fraction} (h : x.Fits w) : cellBits x ≤ 2*w+3 := by
  have aux (i : ℕ) (hi : i ≤ 2^w) : Nat.clog 2 (i+1) ≤ w+1 := by
    apply Nat.clog_le_of_le_pow
    rw [pow_succ]
    have := Nat.two_pow_pos w
    omega
  have hn := aux _ h.2.1
  have hd := aux _ h.2.2
  unfold cellBits
  omega

theorem storage_le {t : List Fraction} (h : small w t) :
    storage t ≤ t.length*(2*w+3) := by
  induction t with
  | nil => simp [storage]
  | cons a l ih =>
    rw [storage,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm _ (2*w+3)]
    exact Nat.add_le_add (cellBits_le (h _ List.mem_cons_self))
      (ih (fun x hx => h x (List.mem_cons_of_mem _ hx)))

theorem SafeField.storage (h : SafeField w f k) (j : ℕ) :
    Interpreter.storage ((f.emit.take j).foldl step []) ≤ w*(2*w+3) :=
  (storage_le (h.stack j).1).trans (Nat.mul_le_mul_right _ (h.stack j).2)

def rate (b r : Overhead) : Overhead :=
  let w := 4*r+8
  let q := b+4+w+4
  w+(2*(1+q*(16*q+16+1))+6)+3*b+24

theorem rate_eq (b r : Overhead) (L : ℕ) :
    rate b r L = Script.budget (b L) (4*r L+8) := rfl

def stackBits (b r : Overhead) : Overhead :=
  rate b r*(2*rate b r+3)

def precision (r : Overhead) : Overhead :=
  const (r.slope+6)*input+input+2+1

theorem precision_eq (r : Overhead) (L : ℕ) :
    precision r L = operationBits r L+1 := rfl

def totalRate (r : Overhead) : Overhead :=
  Walk.price r r + r*(2*rate (precision r) r)

theorem totalRate_eq (r : Overhead) (L : ℕ) :
    totalRate r L =
      Walk.price r r L + r L * (2 * Script.budget (operationBits r L+1) (4*r L+8)) := rfl

theorem space {W : Type} {s : Source W} {r : Overhead} (h : Admitted (r L) s)
    (b : Overhead) (j : ℕ) :
    storage ((s.2.mass.emit.take j).foldl step []) ≤ stackBits b r L ∧
    storage (((angleScript (b L) s.2.angle s.2.piScale).emit.take j).foldl step []) ≤
      stackBits b r L :=
  ⟨(safe h (b L)).1.storage j,(safe h (b L)).2.storage j⟩

end CoulombDynamics.Uniform.Rotation.Interpreter

namespace CoulombDynamics.Execution.MarkedBuilt

open Model CoulombDynamics.Uniform CoulombDynamics.FinalTime
open CoulombDynamics.Uniform.Rotation.Interpreter

variable {n m g w d l L bits : ℕ} {r : Overhead} {ε T : ℝ}
    {p : Parameters} {A : Op n m g} {v : Mode}
    {S : (Config n m g → ℂ) → Prop}
    (x : MarkedBuilt S A ε w (v.scans n * gateBound (r L) n m p T) d l (r L))

theorem tape_total
    (h : x.base.walk.Account bits (v.scans n * gateBound (Walk.price r r L) n m p T)) :
    let b := operationBits r L+1
    ((x.tapeWalk b).load:ℝ) + ((x.sources.map (visits b)).sum:ℝ) ≤
      v.scans n * gateBound (totalRate r L) n m p T := by
  refine (x.tape_work _ h).trans_eq ?_
  rw [totalRate_eq]
  simp only [gateBound,Nat.cast_add,Nat.cast_mul]
  ring

end CoulombDynamics.Execution.MarkedBuilt
