module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Workspace.Borrow.Hadamard

/-!
# Parallel preparation of a uniform bit string

The order of the distinct target wires is irrelevant to the preparation
formula. The very same instruction list has size equal to the number of
wires and fits in one parallel layer.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Execution CoulombDynamics.Workspace.Borrow

variable {W : Type}

def hadamardOn (xs : List W) : Code W :=
  xs.reverse.map fun w => .one w hadamard

@[simp] theorem hadamardOn_length (xs : List W) : (hadamardOn xs).length = xs.length := by
  simp [hadamardOn]

@[simp] theorem hadamardOn_cons (w : W) (xs : List W) :
    hadamardOn (w :: xs) = hadamardOn xs ++ [.one w hadamard] := by simp [hadamardOn]

def hadamardAll (W : Type) [Fintype W] [Address W] : Code W := hadamardOn (Address.entries _)

@[simp] theorem hadamardAll_length (W : Type) [Fintype W] [Address W] :
    (hadamardAll W).length = Fintype.card W := by simp [hadamardAll]

variable [DecidableEq W]

@[simp] theorem mem_hadamard (xs : List W) (w : W) :
    w ∈ Program.support (Code.compile (hadamardOn xs)) ↔ w ∈ xs := by
  induction xs with
  | nil => simp [hadamardOn]
  | cons x xs ih =>
    rw [hadamardOn_cons, Code.compile_append, Program.support_append, Finset.mem_union, ih]
    simp only [Code.compile_cons, Code.compile_nil, Program.support_cons, Program.support_nil,
      Finset.union_empty, Gate.mem_support, Instruction.gate, List.mem_cons]
    have he : w ∈ Set.range (unary x hadamard).wires ↔ w = x :=
      ⟨fun ⟨_,h⟩ => h.symm, fun h => ⟨(0 : Fin 1), h.symm⟩⟩
    rw [he, or_comm]

theorem hadamardOn_parallel (xs : List W) (h : xs.Nodup) :
    RunsIn (Code.compile (hadamardOn xs)) 1 := by
  induction xs with
  | nil => exact RunsIn.empty.weaken (by decide)
  | cons x xs ih =>
    rw [hadamardOn_cons, Code.compile_append]
    apply RunsIn.parallel (ih h.of_cons) (RunsIn.single _)
    apply Finset.disjoint_left.mpr
    intro w hw hw'
    have he := (mem_hadamard xs w).mp hw
    change w ∈ Program.support (Code.compile (hadamardOn [x])) at hw'
    obtain rfl := List.mem_singleton.mp ((mem_hadamard [x] w).mp hw')
    exact (List.nodup_cons.mp h).1 he

theorem hadamardAll_parallel (W : Type) [Fintype W] [Address W] [DecidableEq W] :
    RunsIn (Code.compile (hadamardAll W)) 1 := hadamardOn_parallel _ (Address.nodup _)

variable [Fintype W]

theorem hadamardOn_zero (xs : List W) (h : xs.Nodup) (x : Bits W) :
    Code.eval (hadamardOn xs) x 0 =
      if ∀ j ∉ xs, x j = 0 then amplitude ^ xs.length else 0 := by
  induction xs generalizing x with
  | nil =>
    change (1 : Operator W) x 0 = _
    rw [Matrix.one_apply]
    simp [funext_iff]
  | cons t xs ih =>
    obtain ⟨ht,hn⟩ := List.nodup_cons.mp h
    rw [hadamardOn_cons, Code.eval_append, Code.eval_cons, Code.eval_nil, one_mul]
    let ψ : Bits W → ℂ := fun y => Code.eval (hadamardOn xs) y 0
    change ((unary t hadamard).eval *ᵥ ψ) x = _
    have h₀ : (∀ j ∉ xs, Function.update x t 0 j = 0) ↔ ∀ j ∉ t :: xs, x j = 0 := by
      constructor
      · intro hy j hj
        have h₁ : j ≠ t := fun e => hj (List.mem_cons.mpr (.inl e))
        simpa [h₁] using hy j (fun hx => hj (List.mem_cons_of_mem _ hx))
      · intro hy j hj
        by_cases h₁ : j = t
        · simp [h₁]
        · rw [Function.update_of_ne h₁]
          exact hy _ (by simp [h₁, hj])
    have h₁ : ¬ ∀ j ∉ xs, Function.update x t 1 j = 0 := by
      intro hy
      have hc := hy t ht
      simp at hc
    rw [unary_mulVec, hadamard_mulVec]
    unfold line
    simp only [ψ, ih hn, h₀, ite_eq_right h₁, add_zero, sub_zero, ite_self, List.length_cons,
      pow_succ', mul_ite, mul_zero]

theorem hadamardAll_amplitude [Address W] (x : Bits W) :
    Code.eval (hadamardAll W) x 0 = amplitude ^ Fintype.card W := by
  rw [hadamardAll, hadamardOn_zero _ (Address.nodup _)]
  simp

theorem sqrt_bit_count (W : Type) [Fintype W] [DecidableEq W] :
    Real.sqrt (Fintype.card (Bits W) : ℝ) = Real.sqrt 2 ^ Fintype.card W := by
  rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), ← mul_pow,
    Real.mul_self_sqrt (by norm_num)]
  simp [Bits, Bit]

theorem hadamardAll_zero [Address W] (x : Bits W) :
    Code.eval (hadamardAll W) x 0 = ((Real.sqrt (Fintype.card (Bits W) : ℝ) : ℝ) : ℂ)⁻¹ := by
  rw [hadamardAll_amplitude, amplitude, inv_pow, sqrt_bit_count, Complex.ofReal_pow]

end CoulombDynamics.Leaf
