module

public import CoulombDynamics.Partition.DriverMeaning
public import CoulombDynamics.Execution.Recode

/-!
# Specialization of the bank interface to one caller-supplied interval
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.Window.Driver

open Execution ColorWord Schedule Dispatch.Costs CoulombDynamics.Uniform
open scoped Classical Matrix.Norms.L2Operator
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 640000

variable {n N Q P S w H m g d warm W : ℕ} {leaf : Overhead} {J σ V : Type}

variable (D : System n m g N w σ V) (p : Span V) {ξ T ε : ℝ}

def single (h : D.Valid p Q P ξ T) (hs : p.slots N ≤ S) :
    Layout N S Unit V where
  span _ := p
  cells := Blocks.singleton (Nat.div_pos (h.den.trans (Nat.le_mul_of_pos_left _ (by decide))) p.positive) hs
  fits _ := h.fits

variable (h : D.Valid p Q P ξ T) (hs : p.slots N ≤ S)

def index : D.Data p ≃ (single D p h hs).States D where
  toFun x := fun _ => x
  invFun x := x ()
  left_inv _ := rfl
  right_inv x := by funext i; cases i; rfl

theorem single_valid : (single D p h hs).Valid D Q P S ξ T :=
  ⟨fun _ => h,fun _ => hs⟩

theorem single_value (x y : D.Data p) :
    (single D p h hs).target D T (index D p h hs x) (index D p h hs y) =
      D.target p T x y := by
  rw [Layout.target,Matrix.of_apply,Fintype.prod_unique]
  rfl

theorem single_code (x : D.Data p) :
    (single D p h hs).embedding D (index D p h hs x) = D.encodeAt p h.fits hs x := by
  let A := single D p h hs
  funext t
  obtain ⟨i,a⟩ := t
  change A.write D (index D p h hs x) (i,a) =
    row D.pack D.decode p.e D.address D.src 1 (p.slots N) p.den x i.val a
  by_cases hi : i.val < p.slots N
  · let q : Fin (A.len ()) := ⟨i.val,hi⟩
    have he : A.cells.atRow () q = i := Fin.ext (Nat.zero_add _)
    exact (congrArg (fun j => A.write D (index D p h hs x) (j,a)) he.symm).trans
      (A.write_row D _ () q a)
  have hg : A.cells.gap i := by
    rintro ⟨⟩ hh
    have h₁ : i.val < 0+p.slots N := hh.2
    omega
  rw [Layout.write,A.cells.write_gap _ hg,row,ite_eq_right hi]
  rfl

theorem single_encode {M : Type} :
    (index D p h hs).toEmbedding.trans
      (((single D p h hs).embedding D).trans (pad _ M)) =
    (D.encodeAt p h.fits hs).trans (pad _ M) := by
  apply Function.Embedding.ext
  intro x
  exact congrArg (pad _ M) (single_code D p h hs x)

theorem retag {α β W : Type} [Fintype W] [DecidableEq W] [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {c : Procedure W}
    {e : α ↪ Bits W} {k : β ↪ Bits W} (r : α ≃ β) {M : Matrix α α ℂ} {U : Matrix β β ℂ}
    (he : r.toEmbedding.trans (k.trans (pad W c.Aux)) = e.trans (pad W c.Aux))
    (hu : ∀ x y, U (r x) (r y) = M x y) (hc : c.Acts k U ε) :
    c.Acts e M ε := by
  have hb := Clean.reindex (S := fun _ => True) r hc.clean hu
  rw [he] at hb
  exact hb.operator hc.nonneg

set_option maxHeartbeats 70000 in
theorem Solves.one {c : Procedure (Array S w m g)} (hc : Solves D Q P S ξ T c ε) :
    c.Acts (D.encodeAt p h.fits hs) (D.target p T) ε := by
  exact retag (index D p h hs) (single_encode D p h hs)
    (single_value D p h hs) (Dispatch.acts_cast (hc _ (single_valid D p h hs)))

end CoulombDynamics.Partition.Window.Driver
