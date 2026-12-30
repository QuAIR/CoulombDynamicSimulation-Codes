module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Partition.Interval

/-!
# Parallel use of classical reversible networks

A rate bounds length and scratch per row, and depth for the whole array.
The underlying program and its computation rule are those of `Network`.
In particular the depth proofs refer to the same gate list as the
classical correctness proofs.
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition

open Execution Workspace Workspace.Borrow Workspace.Routing
set_option synthInstance.maxSize 2048

variable {I O V J : Type} [Fintype I] [DecidableEq I] [Fintype O] [Address O] [DecidableEq O]
  [Fintype V] [DecidableEq V] [Fintype J] [Address J] [DecidableEq J] {n m a b : ℕ}

structure Rate (p : Network I O) (n a : ℕ) : Prop where
  size : p.size ≤ n * a
  depth : RunsIn (Code.compile p.body) a

namespace Rate

variable {p : Network I O}

omit [Address O] in
theorem weaken (h : Rate p n a) (hm : n ≤ m) (hb : a ≤ b) : Rate p m b :=
  ⟨h.size.trans (Nat.mul_le_mul hm hb), h.depth.weaken hb⟩

omit [Address O] in
theorem lift (h : Rate p n a) (hb : a ≤ b) : Rate p n b := h.weaken le_rfl hb

omit [Address O] in
theorem single (p : Network I O) : Rate p 1 p.size :=
  ⟨by rw [one_mul], (RunsIn.sequential _).weaken (by rw [Code.length_compile]; exact p.cost_le)⟩

theorem compose {q : Network O V} (h : Rate p n a) (g : Rate q n b) {c : ℕ}
    (hc : Fintype.card O ≤ n * c) : Rate (p.thenNet q) n (a + b + c) := by
  constructor
  · rw [Network.size_thenNet, Nat.mul_add, Nat.mul_add]
    exact Nat.add_le_add (Nat.add_le_add h.size g.size) hc
  · simp only [Network.thenNet, Code.compile_append, Code.compile_onWires]
    exact ((h.depth.map _).serial (g.depth.map _)).weaken (Nat.le_add_right ..)

omit [Address O] in
theorem fork {q : Network I V} (h : Rate p n a) (g : Rate q n b) :
    Rate (p.fork q) n (a+b) := by
  constructor
  · rw [Network.size_fork, Nat.mul_add]
    exact Nat.add_le_add h.size g.size
  · simp only [Network.fork, Code.compile_append, Code.compile_onWires]
    exact (h.depth.map _).serial (g.depth.map _)

end Rate

namespace Parallel

variable {A : Type}

def port (i : J) : (I ⊕ O ⊕ A) ↪ ((J × I) ⊕ (J × O) ⊕ (J × A)) where
  toFun
    | .inl j => .inl (i,j)
    | .inr (.inl j) => .inr (.inl (i,j))
    | .inr (.inr j) => .inr (.inr (i,j))
  inj' := by rintro (u|u|u) (v|v|v) h <;> simp_all

omit [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O] [Fintype J] [DecidableEq J] [Address J] [Address O] in
theorem apart (i j : J) (h : i ≠ j) :
    Apart (port (I := I) (O := O) (A := A) i) (port j) := by
  rintro (u|u|u) (v|v|v) <;> simp [port,h]

/-- One independent copy per row, with an explicit parallel schedule. -/
def rows (J : Type) [Fintype J] [Address J] [DecidableEq J] (p : Network I O) :
    Network (J × I) (J × O) where
  Mem := J × p.Mem
  run x := Function.uncurry fun i => p.run (fun j => x (i,j))
  body := across port (fun _ => p.body)
  labelled := across_labelled port _ (fun _ => p.labelled)
  correct x := by
    choose g hg using fun i => p.correct (fun j => x (i,j))
    refine ⟨Function.uncurry g, ?_⟩
    apply across_moves _ _ apart
    · intro i
      unfold Moves
      convert hg i using 1 <;> funext j <;> rcases j with j|j|j <;> rfl
    rintro (⟨i,j⟩|⟨i,j⟩|⟨i,j⟩) h
    · rfl
    · exact False.elim (h i ⟨.inr (.inl j),rfl⟩)
    · exact False.elim (h i ⟨.inr (.inr j),rfl⟩)

omit [Address O] in
@[simp] theorem rows_eval (p : Network I O) (x : Bits (J × I)) (i : J) (j : O) :
    (rows J p).run x (i,j) = p.run (fun a => x (i,a)) j := rfl

omit [Address O] in
@[simp] theorem rows_size (p : Network I O) :
    (rows J p).size = Fintype.card J * p.size := by
  simp [rows, Network.size, Network.cost, Network.memory, across, length_sweep, Nat.mul_add]
  exact Fintype.card_prod _ _

omit [Address O] in
theorem rows_rate (J : Type) [Fintype J] [Address J] [DecidableEq J] {p : Network I O} (h : Rate p n a) :
    Rate (rows J p) (Fintype.card J * n) a := by
  constructor
  · rw [rows_size, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ h.size
  · exact parallel_sweep _ _ (fun _ => h.depth) apart

omit [Address O] in
theorem row_rate (n : ℕ) (p : Network I O) : Rate (rows (Fin n) p) n p.size := by
  simpa only [Fintype.card_fin, Nat.mul_one] using rows_rate (Fin n) (Rate.single p)

end Parallel

end CoulombDynamics.Partition
