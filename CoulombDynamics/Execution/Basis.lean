module

public import CoulombDynamics.Execution.Control
public import CoulombDynamics.Execution.Encoding

/-!
# Basis-state semantics for reversible subroutines

A phase is part of the specification. Equality on the indicated basis
columns gives a linear identity, including all superpositions.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Execution

open Matrix Fermion
open scoped ComplexConjugate

variable {α β : Type*} {U W : Type}

def ket [DecidableEq α] (a : α) : α → ℂ := Pi.single a 1

theorem ket_apply [DecidableEq α] (a b : α) : ket a b = if b = a then 1 else 0 := by
  by_cases h : b = a <;> simp [ket, h]

@[simp] theorem mulVec_ket [DecidableEq α] [Fintype α] (M : Matrix β α ℂ) (i : α) (j : β) :
    (M *ᵥ ket i) j = M j i := by simp [mulVec, dotProduct, ket_apply]

@[simp] theorem pair_ket [Fintype α] [DecidableEq α] (x : α) (v : α → ℂ) :
    pair (ket x) v = v x := by simp [pair, ket_apply]

@[simp] theorem ampNorm_ket [Fintype α] [DecidableEq α] (x : α) : ampNorm (ket x) = 1 :=
  ampNorm_of_mass (by simp [mass, ket_apply])

theorem different_kets [Fintype α] [DecidableEq α] {x y : α} (h : x ≠ y) :
    ampNorm (ket x - ket y) = Real.sqrt 2 := by
  apply (sq_eq_sq₀ (ampNorm_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [ampNorm_sq, mass, pair_sub_left, pair_sub_right, pair_sub_right, Real.sq_sqrt (by norm_num)]
  simp [ket_apply, h, h.symm]
  norm_num

theorem on_basis [Fintype α] [DecidableEq α] {M N : Matrix β α ℂ}
    (h : ∀ i, M *ᵥ ket i = N *ᵥ ket i) : M = N := by
  ext i j
  simpa using congrFun (h j) i

theorem on_encoding [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : α ↪ β) {M N : Matrix β β ℂ}
    (h : ∀ i, M *ᵥ ket (e i) = N *ᵥ ket (e i)) : M * encode e = N * encode e := by
  ext i j
  simpa [Matrix.mul_apply] using congrFun (h j) i

@[simp] theorem encode_ket [Fintype α] [DecidableEq α] [DecidableEq β] (e : α ↪ β) (x : α) :
    encode e *ᵥ ket x = ket (e x) := by
  funext y
  rw [mulVec_ket, encode_apply, ket_apply]

variable [Fintype W] [DecidableEq W]

def Sends (p : Program W) (x y : Bits W) : Prop := Program.eval p *ᵥ ket x = ket y

def SendsPhase (p : Program W) (x y : Bits W) (r : ℂ) : Prop :=
  Program.eval p *ᵥ ket x = r • ket y

theorem Sends.append {p q : Program W} {x y z : Bits W} (hp : Sends p x y) (hq : Sends q y z) :
    Sends (p ++ q) x z := by
  rw [Sends, Program.eval_append, ← mulVec_mulVec, hp]
  exact hq

theorem Sends.inverse {p : Program W} {x y : Bits W} (hp : Sends p x y) :
    Sends (Program.inverse p) y x := by
  rw [Sends, Program.eval_inverse, ← hp, mulVec_mulVec,
    show (Program.eval p)ᴴ * Program.eval p = 1 from (Program.unitary p).1, one_mulVec]

theorem SendsPhase.append {p q : Program W} {x y z : Bits W} {a b : ℂ}
    (hp : SendsPhase p x y a) (hq : SendsPhase q y z b) :
    SendsPhase (p ++ q) x z (a * b) := by
  rw [SendsPhase, Program.eval_append, ← mulVec_mulVec, hp, Matrix.mulVec_smul, hq, smul_smul]

theorem Sends.phase {p : Program W} {x y : Bits W} (hp : Sends p x y) :
    SendsPhase p x y 1 := by rw [SendsPhase, one_smul]; exact hp

theorem SendsPhase.onWires [Fintype U] [DecidableEq U] {p : Program U}
    (e : U ↪ W) {x y : Bits W} {a : ℂ} (hp : SendsPhase p (x ∘ e) (y ∘ e) a)
    (h : rest e y = rest e x) : SendsPhase (Program.onWires e p) x y a := by
  classical
  funext z
  have he := congrFun hp (z ∘ e)
  rw [mulVec_ket, Pi.smul_apply, ket_apply] at he
  rw [Program.eval_onWires, mulVec_ket, place_apply, he, Pi.smul_apply, ket_apply]
  by_cases hy : z = y
  · subst z
    simp [h]
  rw [ite_eq_right hy, smul_zero]
  by_cases hd : z ∘ e = y ∘ e
  · have hn : rest e z ≠ rest e x := fun hr => hy (bits_ext e hd (hr.trans h.symm))
    rw [ite_eq_right hn, mul_zero]
  · rw [ite_eq_right hd, smul_zero, zero_mul]

theorem Sends.onWires [Fintype U] [DecidableEq U] {p : Program U}
    (e : U ↪ W) {x y : Bits W} (hp : Sends p (x ∘ e) (y ∘ e))
    (h : rest e y = rest e x) : Sends (Program.onWires e p) x y := by
  simpa only [Sends, SendsPhase, one_smul] using hp.phase.onWires e h

theorem unary_not (t : W) (x : Bits W) :
    Sends [unary t notPulse] x (Function.update x t (flipBit (x t))) := by
  let f (x : Bits W) := Function.update x t (flipBit (x t))
  have hf : Function.Involutive f := by
    intro y
    simp [f]
  funext y
  rw [Program.eval_singleton, unary_mulVec, notPulse_mulVec, line, ket_apply, ket_apply]
  have hh : f y = x ↔ y = f x := hf.eq_iff
  simp only [f] at hh
  simp only [hh]

theorem binary_not (t c : W) (h : t ≠ c) (b : Bit) (x : Bits W) :
    Sends [binary t c h b notPulse] x (toggle t c b x) := by
  have hf : Function.Involutive (toggle t c b) := toggle_twice t c h b
  funext y
  rw [Program.eval_singleton, cnot_mulVec, ket_apply, ket_apply]
  simp only [hf.eq_iff]

theorem unary_phase (t : W) (θ : ℝ) (x : Bits W) :
    SendsPhase [unary t (phasePulse θ)] x x
      (if x t = 0 then 1 else Complex.exp ((θ : ℂ) * Complex.I)) := by
  funext y
  rw [Program.eval_singleton, unary_mulVec, phasePulse_matrix, mulVec_diagonal, line_self,
    Pi.smul_apply, smul_eq_mul, ket_apply]
  by_cases h : y = x <;> simp [h]

end CoulombDynamics.Execution
