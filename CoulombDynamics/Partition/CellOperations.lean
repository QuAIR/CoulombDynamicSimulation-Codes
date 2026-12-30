module

public import CoulombDynamics.Partition.CellArray
public import CoulombDynamics.Partition.Instances

/-!
# The four physical signal segments for a whole population of groups
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.Window

open Execution Matrix ColorWord ControlWord
open scoped Classical Matrix.Norms.L2Operator
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 680000

variable {n m g N Q P S w : ℕ} {J V σ : Type}

def wake (N P S w m g : ℕ) (hQ : 4 ≤ Q) (upper : Bool) :
    Program (Register N Q P S w m g) :=
  Bank.across _ _ (switch ((SignalPlan.inner hQ).start Empty (SeedWires N Q P) upper))

def pulse (N P S w m g : ℕ) (hQ : 4 ≤ Q) (upper minus : Bool) :
    Program (Register N Q P S w m g) :=
  Bank.across _ _ (switch ((SignalPlan.inner hQ).reflect Empty (SeedWires N Q P) upper minus))

theorem eval_entry {W : Type} [Fintype W] {i j : DecidableEq W} {p : Program W}
    {x y : Bits W} {a : ℂ} (h : @Program.eval W _ i p x y = a) :
    @Program.eval W _ j p x y = a := by
  rw [Instances.eval (i := j) (j := i)]
  exact h

namespace Layout

variable (A : Layout N S J V) (D : System n m g N w σ V) [Fintype J] (hQ : 4 ≤ Q)

theorem wake_columns (P : ℕ) (upper : Bool)
    (h : (A.wave D Q P hQ upper)ᴴ * A.wave D Q P hQ upper = 1) :
    Program.eval (wake N P S w m g hQ upper) * encode (A.opened D Q P) =
      encode (A.prepared D Q P) * A.wave D Q P hQ upper := by
  refine exact_gate _ _ _ _ h ?_
  rintro ⟨x,z⟩ y
  let c := (SignalPlan.inner hQ).start Empty (SeedWires N Q P) upper
  exact eval_entry <| (Bank.across_entry (A.socket Q) (switch c) (switch_low c) (A.embedding D) x y
    (fun j => atHead (z j)) (fun _ => initial _ _)).trans <|
    congrArg (· * _) (Finset.prod_congr rfl fun j _ => start_entry _ _ _)

theorem pulse_columns (P : ℕ) (upper minus : Bool)
    (h : (A.roll D Q P hQ upper minus)ᴴ * A.roll D Q P hQ upper minus = 1) :
    Program.eval (pulse N P S w m g hQ upper minus) * encode (A.prepared D Q P) =
      encode (A.prepared D Q P) * A.roll D Q P hQ upper minus := by
  refine exact_gate _ _ _ _ h ?_
  rintro ⟨x,z⟩ ⟨y,u⟩
  let c := (SignalPlan.inner hQ).reflect Empty (SeedWires N Q P) upper minus
  exact eval_entry <| (Bank.across_entry (A.socket Q) (switch c) (switch_low c) (A.embedding D) x y
    (fun j => atHead (z j)) (fun j => atHead (u j))).trans <|
    congrArg (· * _) (Finset.prod_congr rfl fun j _ => reflect_entry _ _ _ _ _)

variable [NeZero Q] (P : ℕ) (T : ℝ)

theorem upper_gram
    (h : (A.batch D Q P T).targetᴴ * (A.batch D Q P T).target = 1) :
    (A.wave D Q P hQ true)ᴴ * A.wave D Q P hQ true = 1 := by
  have hU : A.largeTarget D Q T * (A.largeTarget D Q T)ᴴ = 1 :=
    (A.largeTarget_unitary D Q T).2
  have he : A.wave D Q P hQ true =
      (A.batch D Q P T).target * (A.largeTarget D Q T)ᴴ := by
    rw [A.batch_target D hQ,Matrix.mul_assoc,hU,Matrix.mul_one]
  rw [he]
  exact gram_comp _ _ h (by rw [conjTranspose_conjTranspose,hU])

structure Segments (hQ : 4 ≤ Q) : Prop where
  enter :
    Program.eval (wake N P S w m g hQ false) * encode (A.opened D Q P) =
      encode (A.prepared D Q P) * (A.batch D Q P T).input
  toInverse :
    Program.eval (pulse N P S w m g hQ true false) * encode (A.prepared D Q P) =
      encode (A.prepared D Q P) * (A.batch D Q P T).afterFirst
  toLast :
    Program.eval (pulse N P S w m g hQ false true) * encode (A.prepared D Q P) =
      encode (A.prepared D Q P) * (A.batch D Q P T).beforeThird
  leave :
    Program.eval (wake N P S w m g hQ true) * encode (A.opened D Q P) * A.largeTarget D Q T =
      encode (A.prepared D Q P) * (A.batch D Q P T).target

theorem segments (hb : (A.batch D Q P T).Coherent)
    (ht : (A.batch D Q P T).targetᴴ * (A.batch D Q P T).target = 1) :
    A.Segments D P T hQ := by
  have h₀ := hb.input
  have h₁ := hb.afterFirst
  have h₂ := hb.beforeThird
  rw [A.batch_input D hQ] at h₀
  rw [A.batch_afterFirst D hQ] at h₁
  rw [A.batch_beforeThird D hQ] at h₂
  constructor
  · rw [A.batch_input D hQ,A.wake_columns D hQ P false h₀]
  · rw [A.batch_afterFirst D hQ,A.pulse_columns D hQ P true false h₁]
  · rw [A.batch_beforeThird D hQ,A.pulse_columns D hQ P false true h₂]
  rw [A.wake_columns D hQ P true (A.upper_gram D hQ P T ht),A.batch_target D hQ,Matrix.mul_assoc]

end Layout
end CoulombDynamics.Partition.Window
