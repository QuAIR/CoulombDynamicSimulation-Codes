module

public import CoulombDynamics.Partition.NodeStage

/-!
# Applying signs only to the admitted batch

The classical network copies a unary word at each admitted active head.
No sign wire is enabled when the capacity test fails, even if some
individual group has an otherwise valid coloring.
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.Window

open Execution Matrix ColorWord ControlWord
open scoped Classical Matrix.Norms.L2Operator
set_option synthInstance.maxSize 4096

variable {J V D : Type} {S K N Q P : ℕ}

abbrev PhaseBits (S K : ℕ) := Fin S × Fin (K+1)

def phases (S K : ℕ) : Program (PhaseBits S K) :=
  Bank.together fun _ => Code.compile (Wall.phase (K+1))

theorem phases_length (S K : ℕ) : (phases S K).length ≤ S*(K+1) := by
  simpa only [phases,Fintype.card_fin] using
    Bank.together_length (fun _ : Fin S => Code.compile (Wall.phase (K+1)))
      (d := K+1) (fun _ => by rw [Code.length_compile,Wall.phase_length])

theorem phases_depth (S K : ℕ) : RunsIn (phases S K) (K+1) :=
  Bank.together_depth _ (fun _ =>
    (RunsIn.sequential _).weaken (by rw [Code.length_compile,Wall.phase_length]))

def marked (good : Prop) {T : Type} (a : Name T K) : Bits (Fin (K+1)) :=
  if good ∧ a.2 = 0 then Wall.label K a.1.2 else 0

theorem zero_phase (K : ℕ) : Code.eval (Wall.phase (K+1)) 0 0 = 1 := by
  have he := Wall.phase_word (n := K+1) 0
  simp only [Fin.val_zero,Wall.word_zero,pow_zero,one_smul] at he
  simpa [ket_apply] using congrFun he 0

theorem phases_idle (S K : ℕ) : Sends (phases S K) 0 0 := by
  apply Bank.ket_one
  rw [phases,Bank.product_entry]
  exact Finset.prod_eq_one fun _ _ => zero_phase K

theorem marked_phase (good : Prop) {T : Type} (a : Name T K) :
    Code.eval (Wall.phase (K+1)) (marked good a) (marked good a) =
      if good then sign a else 1 := by
  by_cases h : good ∧ a.2 = 0
  · rw [marked,ite_eq_left h,Register.sign_entry,ite_eq_left rfl,mul_one,
      ite_eq_left h.1,sign,ite_eq_left h.2]
  rw [marked,ite_eq_right h,zero_phase]
  simp [sign]
  exact fun hg ht => (h ⟨hg,ht⟩).elim

namespace Layout

variable [Fintype J] (A : Layout N S J V) (z : A.Names Q P) (R : ℕ)

def phaseBits : Bits (PhaseBits S (innerCount Q)) :=
  Bank.patch (A.socket Q) fun j => marked (A.good z R) (z j)

theorem phase_entry :
    Program.eval (phases S (innerCount Q)) (A.phaseBits z R) (A.phaseBits z R) =
      A.factor z R := by
  rw [phases,Bank.product_entry]
  have he : A.factor z R = ∏ j, if A.good z R then sign (z j) else 1 := by
    unfold factor
    split <;> simp_all
  rw [he]
  symm
  refine Fintype.prod_of_injective (A.socket Q) (A.socket Q).injective _ _ ?_ ?_
  · intro i hi
    rw [phaseBits,Bank.patch_off _ _ hi]
    exact zero_phase _
  intro j
  rw [phaseBits,Bank.patch_at]
  exact (marked_phase _ _).symm

end Layout

end CoulombDynamics.Partition.Window
