module

public import CoulombDynamics.Returns.Streaming.ClusterWalk
public import CoulombDynamics.Uniform.Stream.ReturnTimes

/-!
# Charging the control work to the number of periods
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Returns.Streaming

open Execution Fermion Model FinalTime.Builder

open CoulombDynamics.Uniform

variable {n m g w k r N c : ℕ} {a h : ℝ} {l : Run n m g (w+1)}
  {Y : DataProgram n m g w → Prop}

variable {B : ℕ} {P : Parameters}

def Active (n m g w N c : ℕ) (q : DataProgram n m g w) : Prop :=
  Program.Printable c q ∧ Nonempty (Walk N c c q)

theorem expand_groups (hs : Series h a r (Active n m g w N c) k l)
    (hr : r ≤ N) (hn : 1 ≤ N) {G : ℝ} (hv : k*N ≤ volume (k*n) G) :
    Emit n k G (c+10) l := by
  obtain ⟨x⟩ := outerWalk (c:=c+10) hs Segment.gates
    (fun _ hq => ⟨groupWalk h a hr hq.2.some⟩) hn
  obtain ⟨y⟩ := outerWalk (c:=c+11) hs (fun z => z.gates.map some ++ [none])
    (fun _ hq => ⟨markedWalk h a hr hq.2.some⟩) hn
  exact ⟨⟨x.mono hv le_rfl le_rfl⟩,⟨y.mono hv (by omega) (by omega)⟩⟩

theorem with_delays (hh : 0 ≤ h) (hr : r+1 ≤ n) :
    returnBound B n m k P (k*h) + k*((r:ℝ)+1) ≤ returnBound (B+1) n m k P (k*h) := by
  have hr' : (r:ℝ)+1 ≤ n := by exact_mod_cast hr
  have hx := mul_le_mul_of_nonneg_left hr' (Nat.cast_nonneg (α:=ℝ) k)
  have ht := mul_nonneg (Nat.cast_nonneg (α:=ℝ) n)
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) hh) (rate_nonneg n m P))
  unfold returnBound
  push_cast
  linarith

theorem groups_volume (hh : 0 ≤ h) (hr : r+1 ≤ n) :
    k*volume n (gateBound B n m P h) ≤
      volume (k*n) (returnBound (B+1) n m k P (k*h)) := by
  rw [volume,volume,Nat.mul_add]
  apply Nat.add_le_add_left
  apply Nat.le_floor
  have h₀ : 0 ≤ gateBound B n m P h := by
    have := rate_nonneg n m P
    unfold gateBound
    positivity
  rw [Nat.cast_mul]
  exact (mul_le_mul_of_nonneg_left (Nat.floor_le h₀) (Nat.cast_nonneg k)).trans
    ((le_trans (le_of_eq (by unfold gateBound returnBound; ring :
      (k:ℝ)*gateBound B n m P h = returnBound B n m k P (k*h)))
      (le_add_of_nonneg_right (by positivity))).trans (with_delays hh hr))

end CoulombDynamics.Returns.Streaming
