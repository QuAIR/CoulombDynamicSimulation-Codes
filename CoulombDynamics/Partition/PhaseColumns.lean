module

public import CoulombDynamics.Partition.PhaseRows

/-!
# Exact sign columns, including all unpopulated cells
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.Window

open Execution Matrix ColorWord ControlWord
open scoped Classical Matrix.Norms.L2Operator
set_option synthInstance.maxSize 2048

variable {J V D α T : Type} {S K N Q P : ℕ}

theorem sparse_phase (u : Bits (Fin (K+1))) (b : Fin K ⊕ Bool) (h : u ≠ Wall.label K b) :
    Code.eval (Wall.phase (K+1)) u (Wall.label K b) = 0 := by
  rw [Register.sign_entry,ite_eq_right h,mul_zero]

theorem phase_off_zero (u : Bits (Fin (K+1))) (h : u ≠ 0) :
    Code.eval (Wall.phase (K+1)) u 0 = 0 := by
  have he : Wall.label K (.inr true) = 0 := by rw [Wall.label_word,Wall.order_true,Wall.word_zero]
  rw [← he]
  exact sparse_phase _ _ (by rw [he]; exact h)

namespace Layout

variable [Fintype J] (A : Layout N S J V) (z : A.Names Q P) (R : ℕ)

theorem phase_off (u : Bits (PhaseBits S (innerCount Q))) (h : u ≠ A.phaseBits z R) :
    Program.eval (phases S (innerCount Q)) u (A.phaseBits z R) = 0 := by
  obtain ⟨⟨i,b⟩,hi⟩ := Function.ne_iff.mp h
  have hn : u ∘ Bank.port i ≠ A.phaseBits z R ∘ Bank.port i :=
    fun e => hi (congrFun e b)
  rw [phases,Bank.product_entry]
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  by_cases hh : i ∈ Set.range (A.socket Q)
  · obtain ⟨j,rfl⟩ := hh
    rw [phaseBits,Bank.patch_at,marked] at hn ⊢
    split at hn
    · rename_i h₁
      rw [ite_eq_left h₁]
      exact sparse_phase _ _ hn
    rename_i h₁
    rw [ite_eq_right h₁]
    exact phase_off_zero _ hn
  rw [phaseBits,Bank.patch_off _ _ hh] at hn ⊢
  exact phase_off_zero _ hn

variable [Fintype D] [DecidableEq D] [Fintype α] [DecidableEq α]

theorem phase_columns (f : PhaseBits S (innerCount Q) ↪ D) (e : α ↪ Bits D)
    (k : α → A.Names Q P) (h : ∀ x, e x ∘ f = A.phaseBits (k x) R) :
    Program.eval (Program.onWires f (phases S (innerCount Q))) * encode e =
      encode e * Matrix.diagonal (fun x => A.factor (k x) R) := by
  ext x y
  rw [Matrix.mul_diagonal,Program.eval_onWires,Matrix.mul_apply]
  simp only [encode_apply,mul_ite,mul_zero,mul_one,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rw [place_apply,h]
  by_cases he : x = e y
  · subst x
    rw [h,A.phase_entry,ite_eq_left rfl,mul_one,ite_eq_left rfl,one_mul]
  rw [ite_eq_right he,zero_mul]
  split
  · rename_i hr
    rw [A.phase_off _ _ _ (fun hv => he (bits_ext f (hv.trans (h y).symm) hr)),zero_mul]
  rw [mul_zero]

end Layout

end CoulombDynamics.Partition.Window
