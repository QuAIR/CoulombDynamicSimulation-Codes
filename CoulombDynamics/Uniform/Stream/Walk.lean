module

public import CoulombDynamics.Uniform.Stream

/-!
# A stream certificate for a linear-size pass

The rate bounds the largest local burst as well as the number of
control nodes per row, with one extra row for setup and empty arrays.
Each construction below produces a stream, its expansion equality and
its three cost bounds together.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Uniform

open Execution

structure Walk {α : Type} (n r d : ℕ) (p : List α) where
  code : Stream α
  emit : code.emit = p
  bound : code.Bound r d ((n+1)*r)

namespace Walk

variable {α β ι U W : Type} {n r d n' r' d' k l : ℕ} {p q : List α}

def leaf (n : ℕ) (hp : p.length ≤ r) : Walk n (r+1) 0 p where
  code := .leaf p
  emit := rfl
  bound := (Stream.Bound.leaf hp).mono (Nat.le_succ _) le_rfl (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))

def mono (x : Walk n r d p) (hn : n ≤ n') (hr : r ≤ r') (hd : d ≤ d') :
    Walk n' r' d' p where
  code := x.code
  emit := x.emit
  bound := x.bound.mono hr hd (Nat.mul_le_mul (Nat.succ_le_succ hn) hr)

def scale (x : Walk n r d p) (hn : n ≤ k*n') : Walk n' ((k+1)*r) d p where
  code := x.code
  emit := x.emit
  bound := x.bound.mono (Nat.le_mul_of_pos_left _ (by omega)) le_rfl (by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by nlinarith))

def cast (x : Walk n r d p) (he : p = q) : Walk n r d q where
  code := x.code
  emit := x.emit.trans he
  bound := x.bound

def append (x : Walk n r d p) (y : Walk n r' d' q) :
    Walk n (r+r'+1) (max d d'+1) (p++q) where
  code := .append x.code y.code
  emit := by rw [Stream.emit_append,x.emit,y.emit]
  bound := ((x.bound.mono (by omega : r ≤ r+r'+1) (le_max_left d d') le_rfl).append
    (y.bound.mono (by omega) (le_max_right d d') le_rfl)).mono le_rfl le_rfl (by
      rw [Nat.mul_succ,Nat.mul_add]
      omega)

def reverse (x : Walk n r d p) : Walk n r d p.reverse where
  code := x.code.reverse
  emit := by rw [Stream.emit_reverse,x.emit]
  bound := x.bound.reverse

def map (x : Walk n r d p) (g : α → β) : Walk n r d (p.map g) where
  code := x.code.map g
  emit := by rw [Stream.emit_map,x.emit]
  bound := x.bound.map g

def expand (x : Walk n r d p) (g : α → List β) (hg : ∀ a, (g a).length ≤ k) (hk : 1 ≤ k) :
    Walk n (r*k) d (p.flatMap g) where
  code := x.code.expand g
  emit := by rw [Stream.emit_expand,x.emit]
  bound := (x.bound.expand g hg).mono le_rfl le_rfl
    (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ hk))

def inverse {p : Program U} (x : Walk n r d p) : Walk n r d (Program.inverse p) :=
  x.reverse.map Gate.inverse

def onWires {p : Program U} (x : Walk n r d p) (e : U ↪ W) :
    Walk n r d (Program.onWires e p) := x.map (Gate.map e)

def compile {p : Code U} (x : Walk n r d p) : Walk n r d (Code.compile p) :=
  x.map Instruction.gate

def adjoint {p : Code U} (x : Walk n r d p) : Walk n r d (Code.inverse p) :=
  x.reverse.map Instruction.inverse

def embed {p : Code U} (x : Walk n r d p) (e : U ↪ W) :
    Walk n r d (Code.onWires e p) := x.map (Instruction.map e)

variable {f : Fin l → List α}

def loop (x : ∀ i, Walk n r d (f i)) :
    Walk n (l*r+1) (d+1) ((List.finRange l).flatMap f) where
  code := .loop l (fun i => (x i).code)
  emit := by rw [Stream.emit_loop]; exact List.flatMap_congr fun i _ => (x i).emit
  bound := by
    by_cases h : l = 0
    · refine (Stream.Bound.loop (b:=0) (d:=d) (v:=0)
        (f:=fun i => (x i).code) (fun i => False.elim (by have := i.isLt; omega))).mono (by omega) le_rfl ?_
      simp [h]
    refine (Stream.Bound.loop (f:=fun i => (x i).code) (fun i => (x i).bound)).mono
      ((Nat.le_mul_of_pos_left _ (by omega)).trans (Nat.le_succ _)) le_rfl ?_
    rw [Nat.mul_left_comm l,Nat.mul_succ]
    omega

def rows (n : ℕ) (x : ∀ i, Walk 0 r d (f i)) (hl : l ≤ n) :
    Walk n (r+1) (d+1) ((List.finRange l).flatMap f) where
  code := .loop l (fun i => (x i).code)
  emit := by rw [Stream.emit_loop]; exact List.flatMap_congr fun i _ => (x i).emit
  bound := by
    refine (Stream.Bound.loop (f:=fun i => (x i).code) (fun i => (x i).bound)).mono
      (Nat.le_succ _) le_rfl ?_
    rw [Nat.zero_add,one_mul,Nat.mul_succ]
    have : l*r ≤ (n+1)*r := Nat.mul_le_mul_right r (by omega)
    omega

def variableRows {u : Fin l → ℕ} (x : ∀ i, Walk (u i) r d (f i))
    (hl : l ≤ n) (hu : ∑ i, u i ≤ k*n) :
    Walk n ((k+1)*r+1) (d+1) ((List.finRange l).flatMap f) where
  code := .loop l (fun i => (x i).code)
  emit := by rw [Stream.emit_loop]; exact List.flatMap_congr fun i _ => (x i).emit
  bound := by
    refine (Stream.Bound.loop_sum (f:=fun i => (x i).code) (v:=fun i => (u i+1)*r)
      (fun i => (x i).bound)).mono
      ((Nat.le_mul_of_pos_left _ (by omega)).trans (Nat.le_succ _)) le_rfl ?_
    rw [← Finset.sum_mul,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,smul_eq_mul,Nat.mul_one,Nat.mul_succ,← Nat.mul_assoc]
    have hm : (∑ i, u i) + l ≤ (n+1)*(k+1) := by nlinarith
    have := Nat.mul_le_mul_right r hm
    omega

end Walk
end CoulombDynamics.Uniform
