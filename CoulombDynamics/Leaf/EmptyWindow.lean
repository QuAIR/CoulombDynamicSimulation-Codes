module

public import CoulombDynamics.Leaf.WindowClean

/-!
# Inactive and empty intervals

The enable bit is tested without examining the data. On a zero-capacity
interval the generator vanishes, so a disabled call gives the exact target.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator

open CoulombDynamics.Model CoulombDynamics.Frame
open scoped Classical


open CoulombDynamics.Execution CoulombDynamics.Workspace CoulombDynamics.Leaf.Formula
open CoulombDynamics.Partition CoulombDynamics.Leaf.Rates
set_option synthInstance.maxSize 2048

variable {n m g q b w d s : ℕ} {z : FinalTime.Stage} {p : Parameters} {T : ℝ}
  {r : ScalarSample p T b}


namespace WindowSpec

variable {V : Type} [DecidableEq V] {W slots den R a : ℕ} {u δ : ℝ}
  (C : Catalog (Label n r.Replica) V) (e : Fin W ↪ V)

set_option maxHeartbeats 800000
variable {h : 0 < r.beta}
  (index : V → ℕ) (hslots : W ≤ slots) (hS : slots ≤ w)
  (hw : 0 < w) (hr : W < 2^R) (hd : den < 2^R)
  (hn : 1 ≤ n) (hm : 1 ≤ m) (hq : 32 ≤ q) (hW : den*W ≤ 8*r.records n)
  (hi : Interval (z.span r h n m q) u δ)
  (ha : δ * Rates.rate z w m q ≤ 1/2)
  (outside : Rest C e m g) {A : RawScheme (Branch.WindowData.Port z n m g q w d s R) a}

variable {Q L k : ℕ}

omit [DecidableEq V] in
theorem first (a : Local C e m g) :
    code C e index hslots hS den R m g a (head m g R hw) =
      if 0 < slots then 1 else 0 := by
  change Window.row _ _ _ _ _ 1 slots den a 0 (.inl (.inr (.inl ()))) = _
  rw [Window.row]
  split
  · split <;> rfl
  · rfl

include hn hm hq in
theorem generator_nil (hempty : W = 0) (t : ℝ) :
    generator C e den (z.table r h n m g q) outside t = 0 := by
  have hx : C.generator e den (z.table r h n m g q) t = 0 := by
    unfold Catalog.generator activeSum
    apply Finset.sum_eq_zero
    intro d _
    have hd : d = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro j
      have hj := j.isLt
      omega
    rw [hd, Finset.map_empty]
    apply smul_eq_zero_of_right
    unfold cluster
    apply Finset.sum_eq_zero
    intro s hs
    have he := (Finset.mem_filter.mp hs).2
    have hs' : s = ∅ := by simpa using he
    by_contra hne
    have hl := ((z.dense r h g hn hm (by omega : 1 ≤ q)).size s t hne).1
    simp [hs'] at hl
  rw [generator, hx]
  rfl

include hn hm hq in
theorem empty_evolution (hempty : W = 0) (u δ : ℝ) :
    ordered (affine (generator C e den (z.table r h n m g q) outside) u δ) 1 = 1 := by
  rw [ordered]
  have hk (d : ℕ) :
      dysonTerm (affine (generator C e den (z.table r h n m g q) outside) u δ) (d+1) 1 = 0 := by
    rw [dysonTerm_succ]
    simp [affine, generator_nil C e hn hm hq outside hempty]
  simp [hk]

include hn hm hq in
theorem empty (hempty : slots = 0)
    (a : Code (Window.Array w R m g ⊕ Fin k))
    (hoff : ∀ x : Bits (Window.Array w R m g), x (head m g R hw) ≠ 1 →
      Sends (Code.compile a) (Sum.elim x 0) (Sum.elim x 0)) :
    Clean ((code C e index hslots hS den R m g).trans (pad _ (Fin k)))
      (fun _ => True) (Code.compile a)
      (ordered (affine (generator C e den (z.table r h n m g q) outside) u δ) 1)
      (unitError Q) := by
  rw [empty_evolution C e hn hm hq outside (by omega)]
  apply Clean.of_operator
  rw [Matrix.mul_one]
  let E := code C e index hslots hS den R m g
  have hf : Program.eval (Code.compile a) * encode (E.trans (pad _ (Fin k))) =
      encode (E.trans (pad _ (Fin k))) := by
    apply on_basis
    intro x
    rw [← mulVec_mulVec, encode_ket]
    apply hoff (E x)
    change code C e index hslots hS den R m g x _ ≠ _
    rw [first, ite_eq_right (by omega)]
    decide
  rw [hf, sub_self, norm_zero]
  exact (unitError_pos Q).le

end WindowSpec
end CoulombDynamics.Leaf
