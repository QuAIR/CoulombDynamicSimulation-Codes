module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Leaf.Scheme

/-!
# Keep the input on a zero-amplitude branch

The downward reciprocal-pi approximation is strictly positive at the
working precision. The exact zero test is thus an integer test on the
unrounded signed scale before the ticket threshold is applied.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Execution CoulombDynamics.Frame CoulombDynamics.Workspace

theorem Polar.contraction_pos {s : ℕ} (hs : 8 ≤ s) : 0 < contraction s := by
  have hp := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hs
  have hh : 8 * unitError s < 1 := by
    rw [unitError,← mul_div_assoc,div_lt_one (by positivity)]
    norm_num at hp
    linarith
  linarith [contraction_error s]

theorem Polar.Models.scale_eq_zero {a : Polar} {x : ℂ} {s k : ℕ}
    (ha : a.Models s k x) (hs : 8 ≤ s) : a.scale = 0 ↔ x = 0 := by
  constructor
  · intro hz
    obtain ⟨j,_,he⟩ := ha
    have hv : a.value = 0 := by simp [Polar.value,hz]
    rw [hv,eq_comm] at he
    exact (smul_eq_zero.mp he).resolve_left (pow_pos (contraction_pos hs) _).ne'
  · intro hx
    rw [hx] at ha
    exact ha.zero

structure RawScheme (I : Type) [Fintype I] [Address I] [DecidableEq I] (b : ℕ) extends Scheme I b where
  enabled : Network I Unit

namespace RawScheme

open Network

variable {I : Type} [Fintype I] [Address I] [DecidableEq I] {b s q : ℕ} (A : RawScheme I b)

def protect : Scheme I b :=
  { A.toScheme with
    move := Expr.assemble fun i =>
      chooseBit A.enabled (A.move.thenNet (bit i)) (bit i) }

theorem protect_run (x : Bits I) :
    A.protect.move.run x = if A.enabled.run x () = 1 then A.move.run x else x := by
  funext i
  simp only [protect,Expr.assemble_run,run_chooseBit,run_thenNet,run_bit]
  split <;> rfl

def cost (n b t : ℕ) := Scheme.cost n b (t+n*(2*t+2*n+21))

theorem budget (s : ℕ) (r : I → Bool) {t : ℕ}
    (hm : A.move.size ≤ t) (he : A.enabled.size ≤ t)
    (ha : A.allow.size ≤ t) (hp : A.angle.size ≤ t) :
    (A.protect.check s r).budget ≤ cost (Fintype.card I) b t := by
  unfold cost
  apply Scheme.check_cost
  · unfold protect
    refine le_add_left ?_
    apply (Expr.assemble_size _ (t:=2*t + Fintype.card I + 18) ?_).trans
    · rw [show 2*t + Fintype.card I + 18 + Fintype.card I + 3 =
        2*t+2*Fintype.card I+21 by omega]
    · intro i
      rw [size_chooseBit,size_thenNet,size_bit]
      omega
  · exact ha.trans (Nat.le_add_right _ _)
  · exact hp.trans (Nat.le_add_right _ _)

variable {ι α : Type*} {K : Channel ι α}
    (P : Prediction K s q) (E : ι × (Fin (2^s) × α) ↪ Bits I)

theorem compiles (hs : 8 ≤ s) (r : I → Bool) (f : α → α) (hf : Function.Involutive f)
    (hk : K.Retraces f)
    (hr : ∀ x j a, Mask.act r (E (x,j,a)) = E (x,j,f a))
    (hm : ∀ x j a, K.amp (x,a) ≠ 0 →
      A.move.run (E (x,j,a)) = E ((K.forward (x,a)).1,j,(K.forward (x,a)).2))
    (he : ∀ x j a, A.enabled.run (E (x,j,a)) () = 1 ↔ (P.amplitude (x,a)).scale ≠ 0)
    (ha : ∀ x (j : Fin (2^s)) a, A.allow.run (E (x,j,a)) () = 1 ↔
      j.val < (P.amplitude (x,a)).count s)
    (hp : ∀ x (j : Fin (2^s)) a, j.val < (P.amplitude (x,a)).count s →
      signedValue (A.angle.run (E (x,j,a))) = (P.amplitude (x,a)).phaseCode s) :
    (A.protect.check s r).Compiles E P.tickets.channel := by
  have h (x : ι) j a : A.enabled.run (E (x,j,a)) () = 1 ↔ K.amp (x,a) ≠ 0 :=
    (he x j a).trans (not_congr ((P.models (x,a)).scale_eq_zero hs))
  apply A.protect.compiles P E r f hf hk hr _ _ ha hp
  · intro x j a hk'
    rw [protect_run,ite_eq_left ((h x j a).mpr hk'),hm x j a hk']
  · rintro ⟨x,j,a⟩
    rw [protect_run]
    split
    next hh =>
      rw [hm x j a ((h x j a).mp hh)]
      exact Set.mem_range_self _
    · exact Set.mem_range_self _

end RawScheme
end CoulombDynamics.Leaf
