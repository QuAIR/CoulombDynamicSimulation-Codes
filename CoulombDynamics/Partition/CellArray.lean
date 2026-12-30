module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Partition.Cell
public import CoulombDynamics.Partition.Invocation

/-!
# Binding a gate bank to all large heads in a layout
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition

open Execution Matrix ColorWord ControlWord
open scoped Classical Matrix.Norms.L2Operator
set_option synthInstance.maxSize 2048

namespace Bank

variable {D I W J α : Type} (e : J ↪ I)

def patch (v : J → Bits W) : Bits (I × W) := Function.uncurry (Function.extend e v 0)

theorem patch_at (v : J → Bits W) (j : J) : patch e v ∘ port (e j) = v j :=
  e.injective.extend_apply _ _ _

theorem patch_off (v : J → Bits W) {i : I} (h : i ∉ Set.range e) :
    patch e v ∘ port i = 0 :=
  Function.extend_apply' _ _ i h

def across (D I : Type) [Fintype I] [Address I] (p : Program W) : Program (D ⊕ I × W) :=
  Program.onWires Function.Embedding.inr (together (fun _ => p))

variable [Fintype D] [DecidableEq D] [Fintype I] [Address I] [DecidableEq I]
  [Fintype W] [DecidableEq W] [Fintype J] [DecidableEq α]

theorem across_entry (p : Program W) (hp : Program.eval p 0 0 = 1)
    (d : α ↪ Bits D) (x y : α) (v u : J → Bits W) :
    Program.eval (across D I p) (Sum.elim (d x) (patch e v)) (Sum.elim (d y) (patch e u)) =
      (∏ j, Program.eval p (v j) (u j)) * (1 : Matrix α α ℂ) x y := by
  rw [across,placed_entry]
  change (1 : Operator D) (d x) (d y) *
    (∏ i, Program.eval p (patch e v ∘ port i) (patch e u ∘ port i)) = _
  rw [mul_comm]
  simp only [Matrix.one_apply,d.injective.eq_iff]
  apply congrArg (· * _)
  symm
  refine Fintype.prod_of_injective e e.injective _ _ ?_ ?_
  · intro i hi
    rw [patch_off _ _ hi,patch_off _ _ hi,hp]
  intro j
  rw [patch_at,patch_at]

end Bank

namespace Window

abbrev CellRow (N Q P : ℕ) := Cell (SeedWires N Q P) (innerCount Q)
abbrev Keys (N Q P S : ℕ) := Fin S × CellRow N Q P
abbrev Register (N Q P S w m g : ℕ) := Array S w m g ⊕ Keys N Q P S

namespace Layout

variable {n m g N Q P S w : ℕ} {J V σ : Type} (A : Layout N S J V)
  (D : System n m g N w σ V)

def socket (Q : ℕ) : A.jobs Q ↪ Fin S :=
  (Function.Embedding.subtype _).trans A.heads

def opened (Q P : ℕ) : A.States D ↪ Bits (Register N Q P S w m g) where
  toFun x := Sum.elim (A.embedding D x) (Bank.patch (A.socket Q) (fun _ => initial _ _))
  inj' _ _ h := (A.embedding D).injective (funext fun i => congrFun h (.inl i))

def flags (z : A.Names Q P) := Bank.patch (A.socket Q) (fun j => atHead (z j))

def prepared (Q P : ℕ) : A.Joint D Q P ↪ Bits (Register N Q P S w m g) where
  toFun x := Sum.elim (A.embedding D x.1) (A.flags x.2)
  inj' x y h := by
    refine Prod.ext ((A.embedding D).injective (funext fun i => congrFun h (.inl i))) ?_
    have ht : A.flags x.2 = A.flags y.2 := funext fun i => congrFun h (.inr i)
    funext j
    apply atHead_injective
    have he := congrArg (fun f : Bits (Keys N Q P S) => f ∘ Bank.port (A.socket Q j)) ht
    change A.flags x.2 ∘ Bank.port (A.socket Q j) = A.flags y.2 ∘ Bank.port (A.socket Q j) at he
    rwa [flags,flags,Bank.patch_at,Bank.patch_at] at he

theorem flags_head (z : A.Names Q P) (j : A.jobs Q) :
    A.flags z ∘ Bank.port (A.socket Q j) = atHead (z j) :=
  Bank.patch_at _ _ _

theorem flags_off (z : A.Names Q P) {i : Fin S} (h : i ∉ Set.range (A.socket Q)) :
    A.flags z ∘ Bank.port i = 0 := Bank.patch_off _ _ h

theorem flags_key (z : A.Names Q P) (i : Fin S) (r : Internal N Q P) :
    A.flags z (i,sense _ _ r) = A.controls z (i,r) := by
  by_cases hi : i ∈ Set.range (A.socket Q)
  · obtain ⟨j,rfl⟩ := hi
    change (A.flags z ∘ Bank.port (A.socket Q j)) (sense _ _ r) = A.controls z (A.cells.head j.val,r)
    rw [A.flags_head,A.controls_head,signature,dite_eq_left j.property]
    exact congrFun (sense_head (z j)) r
  change (A.flags z ∘ Bank.port i) (sense _ _ r) = _
  rw [A.flags_off z hi]
  rcases A.cells.cases_row i with hg|⟨j,q,rfl⟩
  · exact (A.cells.write_gap _ hg r).symm
  rw [controls,A.cells.write_row]
  split
  · rename_i hq
    have hn : ¬(A.span j).internal N Q := fun hj => hi
      ⟨⟨j,hj⟩,Fin.ext (show A.cells.start j = A.cells.start j + q.val by omega)⟩
    rw [signature,dite_eq_right hn]
    rfl
  rfl

end Layout
end Window
end CoulombDynamics.Partition
