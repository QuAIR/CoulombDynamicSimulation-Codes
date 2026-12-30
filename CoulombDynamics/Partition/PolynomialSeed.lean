module

public import CoulombDynamics.Partition.Uniform

/-!
# A common finite-field seed for all palette sizes

The actual seed is a list of `k` field elements. The comparison law alone
uses auxiliary independent digits in `Fin b`. The map from a uniform cell
and one such digit to a color and its remainder is an exact bijection.
This finite construction avoids any continuous auxiliary randomness.
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.Seed

open Finset Polynomial
open scoped Classical BigOperators

variable {F V I : Type*} [Field F] [Fintype F] [Fintype I] [DecidableEq I]
  {k M b : ℕ}

def evaluate (a : Fin k → F) (x : F) : F := ∑ i, a i * x ^ i.val

omit [Fintype F] in
theorem evaluate_add (a a' : Fin k → F) (x : F) :
    evaluate (a + a') x = evaluate a x + evaluate a' x := by
  simp only [evaluate, Pi.add_apply, add_mul, sum_add_distrib]

omit [Fintype F] in
theorem evaluate_coeff (p : F[X]) (h : p.natDegree < k) (x : F) :
    evaluate (fun i : Fin k => p.coeff i.val) x = p.eval x := by
  rw [evaluate, Fin.sum_univ_eq_sum_range (fun i => p.coeff i * x ^ i), eval_eq_sum_range' h]

omit [Fintype F] in
theorem evaluate_surjective {z : I → F} (hz : Function.Injective z) (hk : 0 < k)
    (hi : Fintype.card I ≤ k) :
    Function.Surjective (fun a : Fin k → F => fun i => evaluate a (z i)) := by
  intro y
  let p := Lagrange.interpolate univ z y
  have hp : p.natDegree < k := by
    by_cases he : p = 0
    · simpa [he] using hk
    rw [natDegree_lt_iff_degree_lt he]
    exact (Lagrange.degree_interpolate_lt y hz.injOn).trans_le (by simpa using hi)
  refine ⟨fun i => p.coeff i.val, ?_⟩
  funext i
  exact (evaluate_coeff p hp (z i)).trans
    (Lagrange.eval_interpolate_at_node _ hz.injOn (mem_univ _))

/-- Every allowed collection of distinct evaluation points is exactly uniform. -/
theorem evaluate_uniform {z : I → F} (hz : Function.Injective z) (hk : 0 < k)
    (hi : Fintype.card I ≤ k) :
    Uniform (fun a : Fin k → F => fun i => evaluate a (z i)) :=
  Uniform.additive _ (fun a a' => funext fun _ => evaluate_add a a' _)
    (evaluate_surjective hz hk hi)

theorem evaluate_single (x : F) (hk : 0 < k) : Uniform (fun a : Fin k → F => evaluate a x) := by
  refine Uniform.additive _ (fun a a' => evaluate_add a a' _) ?_
  intro y
  have hs := evaluate_surjective (z := fun _ : Unit => x)
    (fun _ _ _ => Subsingleton.elim _ _) hk (by simpa using (show 1 ≤ k from hk)) (fun _ => y)
  obtain ⟨a, ha⟩ := hs
  exact ⟨a, congrFun ha ()⟩

/-- Reinterpret the same pair of finite digits in the opposite radix order. -/
def shuffle (M b : ℕ) : Fin M × Fin b ≃ Fin b × Fin M :=
  finProdFinEquiv.trans ((finCongr (Nat.mul_comm M b)).trans finProdFinEquiv.symm)

def digit (x : Fin M) (u : Fin b) : Fin b := (shuffle M b (x, u)).1

theorem digit_val (x : Fin M) (u : Fin b) : (digit x u).val = (u.val + b * x.val) / M := rfl

variable [NeZero b]

/-- Color obtained by rounding down at the left endpoint of a cell. -/
def floorColor (b : ℕ) [NeZero b] (x : Fin M) : ZMod b := ZMod.finEquiv b (digit x 0)

/-- Only the proof uses the extra digit. -/
def jitter (x : Fin M) (u : Fin b) : ZMod b := ZMod.finEquiv b (digit x u)

/-- The shared seed is exactly the coefficient vector. -/
def actual (b : ℕ) [NeZero b] (bits : F ≃ Fin M) (z : V → F)
    (a : Fin k → F) (v : V) := floorColor b (bits (evaluate a (z v)))

/-- The comparison law with a fresh digit on each record. -/
def ideal (b : ℕ) [NeZero b] (bits : F ≃ Fin M) (z : V → F)
    (p : (Fin k → F) × (V → Fin b)) (v : V) :=
  jitter (bits (evaluate p.1 (z v))) (p.2 v)

variable [Fintype V] [DecidableEq V]

theorem ideal_law (bits : F ≃ Fin M) {z : V → F}
    (hz : Function.Injective z) (hk : 0 < k) (b : ℕ) [NeZero b] :
    ColorWord.LocalLaw (ideal (k := k) b bits z) k := by
  refine localLaw_of_restrict fun S hS => ?_
  let : Nonempty (Fin M) := ⟨bits 0⟩
  have hu := evaluate_uniform (z := fun i : S => z i.val)
    (hz.comp Subtype.val_injective) hk (by simpa using hS)
  have hX := (Uniform.map_points (V := S) bits).comp hu
  have hY := Uniform.restrict S (Fin b)
  have hr := (Uniform.equiv (parallel (↥S) (shuffle M b))).comp (hX.pair hY)
  exact (Uniform.map_points (V := S) (ZMod.finEquiv b).toEquiv).comp
    ((Uniform.fst _ _).comp hr)

end CoulombDynamics.Partition.Seed
