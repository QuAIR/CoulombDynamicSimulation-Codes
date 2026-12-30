module

public import CoulombDynamics.Workspace.Borrow.Amplify

/-!
# Reusing one bank throughout a list of color calls

The programs run in the reverse of the displayed matrix-product order.
The induction applies the next promised guarantee only to the ideal
prefix. Thus neither small leakage nor imperfect clearing can invalidate
a subsequent use of the same physical donor.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Borrow

open Execution Matrix
open CoulombDynamics.Model (Config Op)
open CoulombDynamics.Partition (blockDiagonal_gram)

variable {n m g k : ℕ} {W β I : Type} [Fintype W] [DecidableEq W] [Fintype β] [DecidableEq β]
  {e : Config n m g × β ↪ Bits W} {p : Fin k × Bool ↪ Fin n}
  {U V : β → Op n m g} {q r : Program W} {ε η : ℝ}

/-- A clean implementation together with the reusable-sector invariant
of the exact action. -/
structure Reusable (e : Config n m g × β ↪ Bits W) (p : Fin k × Bool ↪ Fin n)
    (q : Program W) (U : β → Op n m g) (η : ℝ) : Prop where
  unitary (z : β) : U z ∈ Matrix.unitaryGroup _ ℂ
  respects (z : β) : Respects p (U z)
  clean : Clean e (SeedPaired p) q (blockDiagonal U) η

theorem Reusable.block_unitary (h : Reusable e p q U η) :
    blockDiagonal U ∈ Matrix.unitaryGroup _ ℂ := by
  rw [mem_unitaryGroup_iff']
  exact blockDiagonal_gram _ (fun z => (h.unitary z).1)

theorem Reusable.append (hq : Reusable e p q U ε) (hr : Reusable e p r V η) :
    Reusable e p (q ++ r) (fun z => V z * U z) (ε + η) where
  unitary z := mul_mem (hr.unitary z) (hq.unitary z)
  respects z := (hr.respects z).mul (hq.respects z)
  clean := by
    rw [blockDiagonal_mul]
    exact hq.clean.append hr.clean hq.block_unitary (fun _ => seedPaired_block p hq.respects)

theorem Reusable.reverse (h : Reusable e p q U ε) :
    Reusable e p (Program.inverse q) (fun z => (U z)ᴴ) ε where
  unitary z := by
    rw [mem_unitaryGroup_iff,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_conjTranspose]
    exact (h.unitary z).1
  respects z := (h.respects z).adjoint
  clean := by
    rw [← blockDiagonal_conjTranspose]
    apply h.clean.inverse h.block_unitary
    rw [blockDiagonal_conjTranspose]
    exact fun _ => seedPaired_block p (fun z => (h.respects z).adjoint)

theorem Reusable.idle (e : Config n m g × β ↪ Bits W) (p : Fin k × Bool ↪ Fin n) :
    Reusable e p [] (fun _ => 1) 0 where
  unitary _ := one_mem _
  respects _ := Respects.one p
  clean := by
    change Clean e (SeedPaired p) [] (blockDiagonal (1 : β → Op n m g)) 0
    rw [blockDiagonal_one]
    intro ψ _
    simp [Execution.residual,Fermion.ampNorm]

def series (f : I → Program W) (l : List I) := l.reverse.flatMap f

omit [Fintype W] [DecidableEq W] in
theorem series_length (f : I → Program W) {L : ℕ} (hl : ∀ i, (f i).length ≤ L)
    (l : List I) : (series f l).length ≤ l.length * L := by
  induction l with
  | nil => simp [series]
  | cons i l ih =>
    rw [show series f (i::l) = series f l ++ f i by simp [series],
      List.length_append,List.length_cons,Nat.succ_mul]
    exact Nat.add_le_add ih (hl i)

theorem Reusable.run {f : I → Program W} {G : I → β → Op n m g}
    (hf : ∀ i, Reusable e p (f i) (G i) η) (l : List I) :
    Reusable e p (series f l) (fun z => (l.map (fun i => G i z)).prod) (l.length * η) := by
  induction l with
  | nil =>
    simp only [series,List.reverse_nil,List.flatMap_nil,List.map_nil,List.prod_nil,
      List.length_nil,Nat.cast_zero,zero_mul]
    exact Reusable.idle _ _
  | cons i l ih =>
    rw [show series f (i::l) = series f l ++ f i by simp [series],
      List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact ih.append (hf i)

end CoulombDynamics.Workspace.Borrow
