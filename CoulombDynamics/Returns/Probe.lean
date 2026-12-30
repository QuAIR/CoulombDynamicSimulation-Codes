module

public import CoulombDynamics.Returns.Signal

/-!
# The interval test for an arbitrary fixed circuit

Each interval can use its own test input. The input passed to the actual
circuit is the inverse ideal evolution of the selected interval-start state.
There is no change of input during an execution.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Returns

open Matrix Fermion Execution
open scoped Matrix.Norms.L2Operator

def Witness (n m g : ℕ) (M : Model.Op n m g) (S a C : ℝ) : Prop :=
  ∃ (ψ : Model.Config n m g → ℂ) (o : Matrix (Model.Record m g) (Model.Record m g) ℂ),
    Alternating ψ ∧ pair ψ ψ = 1 ∧ o.IsHermitian ∧ ‖o‖ ≤ 1 ∧
    pair ψ (liftOne o ψ) = 0 ∧ mass (liftOne o ψ) ≤ n ∧
    a*S ≤ (pair (M *ᵥ ψ) (liftOne o (M *ᵥ ψ))).re ∧
    mass (liftOne o (M *ᵥ ψ)) ≤ (Real.sqrt n + C*S)^2

variable {n m g : ℕ} {D W : Type} [Fintype D] [DecidableEq D] [Fintype W] [DecidableEq W]

/-- A cut promises only a bound on the reduced density matrix of all
original data wires. There is no work- or reference-state requirement. -/
def AtCut (e : Model.Record m g ↪ Bits D) (p : Program (Wires n D W))
    (U : Model.Op n m g) (ε : ℝ) : Prop :=
  ∀ ψ : Model.Config n m g → ℂ, Alternating ψ → pair ψ ψ = 1 →
    distance (dataWires n D W)
      (Program.eval p *ᵥ (encode (initial n W e) *ᵥ ψ))
      (encode (initial n W e) *ᵥ (U *ᵥ ψ)) ≤ ε

variable {e : Model.Record m g ↪ Bits D} {p q : Program (Wires n D W)}
    {U : Model.Op n m g} {S a C ε : ℝ}

theorem AtCut.of_clean (hp : Clean (initial n W e) Alternating p U ε)
    (hu : U ∈ unitaryGroup _ ℂ) : AtCut e p U ε := by
  intro ψ hψ hn
  have hm : ampNorm ψ = 1 := ampNorm_of_mass (by rw [mass, hn, Complex.one_re])
  refine (distance_le_joint _ _ _ ?_ ?_).trans (hp.input hψ hn)
  · rw [ampNorm_unitary (Program.unitary p), ampNorm_encode, hm]
  · rw [ampNorm_encode, ampNorm_unitary hu, hm]

theorem AtCut.initial (e : Model.Record m g ↪ Bits D) (n : ℕ) (W : Type)
    [Fintype W] [DecidableEq W] (hε : 0 ≤ ε) :
    AtCut e ([] : Program (Wires n D W)) 1 ε :=
  .of_clean ((Clean.nil _ _).weaken hε) (unitaryGroup _ ℂ).one_mem

theorem Witness.test {M : Model.Op n m g} (hw : Witness n m g M S a C)
    (hn : 2 ≤ n) (hS : 0 ≤ S) (ha : 0 < a) (he : 0 ≤ ε) (htol : ε ≤ tolerance a C)
    (hu : M ∈ unitaryGroup _ ℂ) (halt : ∀ ψ, Alternating ψ → Alternating (M *ᵥ ψ))
    (e : Model.Record m g ↪ Bits D) (q : Program (Wires n D W))
    (hs : ∀ ψ, Alternating ψ → pair ψ ψ = 1 →
      ∃ x, distance (dataWires n D W) x (encode (initial n W e) *ᵥ ψ) ≤ ε ∧
        distance (dataWires n D W) (Program.eval q *ᵥ x)
          (encode (initial n W e) *ᵥ (M *ᵥ ψ)) ≤ ε) :
    (q.untouchedRecords.card : ℝ) * S^2 ≤ 40 / a^2 * ε * (n : ℝ)^2 := by
  obtain ⟨ψ,X,hψ,hunit,hX,hcon,hzero,hstart,hsig,hend⟩ := hw
  obtain ⟨x,h₁,h₂⟩ := hs ψ hψ hunit
  let s := q.untouchedRecords
  have htest := untouched_test e q x ψ (M *ᵥ ψ) h₁ h₂ hX
  have hm : mass ψ = 1 := by rw [mass, hunit, Complex.one_re]
  have hm' : mass (M *ᵥ ψ) = 1 := (mass_unitary hu _).trans hm
  have hn₀ : 0 < n := by omega
  have hn' : (0:ℝ) < n := by exact_mod_cast hn₀
  have hk : (s.card : ℝ) ≤ n := by exact_mod_cast (show s.card ≤ n by simpa using s.card_le_univ)
  have hv := halt _ hψ
  apply signal_bound (Nat.cast_nonneg _) hn' ha he htol
  refine le_trans ?_ (htest.trans (mul_le_mul_of_nonneg_left
    (le_trans ?_ (spread_bound (S:=S) (C:=C) (Nat.cast_nonneg _) hn' hk)) (by positivity)))
  · rw [sample_mean hv X hn₀, sample_mean hψ X hn₀, hzero, Complex.zero_re, mul_zero,
      sub_zero]
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left hsig (by positivity)) 2
  · exact add_le_add
      ((sample_square_le hv hm' hcon hn s).trans
        (add_le_add_left (mul_le_mul_of_nonneg_left hend (sq_nonneg _)) _))
      ((sample_square_le hψ hm hcon hn s).trans
        (add_le_add_left (mul_le_mul_of_nonneg_left hstart (sq_nonneg _)) _))

theorem interval_untouched (b : Model.Picture) (P : Model.Parameters) (t h : ℝ)
    (hn : 2 ≤ n) (hS : 0 ≤ S) (ha : 0 < a) (he : 0 ≤ ε) (htol : ε ≤ tolerance a C)
    (hw : Witness n m g (Model.step b P t h) S a C)
    (hs : AtCut e p (Model.target b P t) ε)
    (ht : AtCut e (p ++ q) (Model.target b P (t+h)) ε) :
    (q.untouchedRecords.card : ℝ) * S^2 ≤ 40 / a^2 * ε * (n : ℝ)^2 := by
  refine hw.test hn hS ha he htol (Model.step_unitary b P t h)
    (fun _ => Model.preserves_fermions fun π => Model.permOp_step b P π t h) e q ?_
  intro ψ hψ hm
  let χ := (Model.target b P t)ᴴ *ᵥ ψ
  have hχ := Model.pullback_alternating b P t hψ
  have hu : (Model.target b P t : Model.Op n m g)ᴴ ∈ unitaryGroup _ ℂ := by
    rw [mem_unitaryGroup_iff]
    change (Model.target b P t : Model.Op n m g)ᴴ * (Model.target b P t)ᴴᴴ = 1
    rw [conjTranspose_conjTranspose]
    exact (Model.target_unitary b P t).1
  have hunit : pair χ χ = 1 := (pair_unitary hu ψ ψ).trans hm
  refine ⟨Program.eval p *ᵥ (encode (initial n W e) *ᵥ χ), ?_, ?_⟩
  · have h₀ := hs χ hχ hunit
    rw [show Model.target b P t *ᵥ χ = ψ from Model.target_pullback b P t ψ] at h₀
    exact h₀
  · have h₁ := ht χ hχ hunit
    rw [Program.eval_append, ← mulVec_mulVec] at h₁
    rw [Model.step, ← mulVec_mulVec]
    exact h₁

theorem interval_gate_floor (b : Model.Picture) (P : Model.Parameters) (t h : ℝ)
    (hn : 2 ≤ n) (hS : Real.sqrt n ≤ S) (ha : 0 < a) (he : 0 ≤ ε)
    (htol : ε ≤ tolerance a C) (hw : Witness n m g (Model.step b P t h) S a C)
    (hs : AtCut e p (Model.target b P t) ε)
    (ht : AtCut e (p ++ q) (Model.target b P (t+h)) ε) :
    n ≤ 4 * q.length := by
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hS' : 0 < S := (Real.sqrt_pos.mpr hn').trans_le hS
  have hq := interval_untouched b P t h hn hS'.le ha he htol hw hs ht
  have hh := half_threshold hn' hq (fixed_threshold hn' ha he htol hS) hS'
  have hd : 2 * q.untouchedRecords.card ≤ n := by
    exact_mod_cast (show 2 * (q.untouchedRecords.card : ℝ) ≤ n by linarith)
  have := Program.card_untouched q
  omega

end CoulombDynamics.Returns
