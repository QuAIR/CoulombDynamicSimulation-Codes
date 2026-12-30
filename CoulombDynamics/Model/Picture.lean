module

public import CoulombDynamics.Model.Evolution

/-!
# Targets, intervals and exchange sectors

The interval input can be prescribed independently of the start time
because the inverse evolution preserves the fermionic sector.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Model

open Matrix Fermion

variable {n m g : ℕ}

inductive Picture
  | laboratory
  | interaction
  deriving DecidableEq

def target (b : Picture) (p : Parameters) (t : ℝ) : Op n m g :=
  match b with
  | .laboratory => lab p t
  | .interaction => interaction p t

def step (b : Picture) (p : Parameters) (t h : ℝ) : Op n m g :=
  target b p (t+h) * (target b p t)ᴴ

@[simp] theorem target_zero (b : Picture) (p : Parameters) :
    (target b p 0 : Op n m g) = 1 := by cases b <;> simp [target]

theorem target_unitary (b : Picture) (p : Parameters) (t : ℝ) :
    (target b p t : Op n m g) ∈ unitaryGroup _ ℂ := by
  cases b
  · exact lab_unitary _ _
  · exact interaction_unitary _ _

theorem step_unitary (b : Picture) (p : Parameters) (t h : ℝ) :
    (step b p t h : Op n m g) ∈ unitaryGroup _ ℂ :=
  (unitaryGroup _ ℂ).mul_mem (target_unitary b p _)
    (by
      rw [mem_unitaryGroup_iff]
      change (target b p t : Op n m g)ᴴ * ((target b p t)ᴴ)ᴴ = 1
      rw [conjTranspose_conjTranspose]
      exact (target_unitary b p t).1)

theorem step_target (b : Picture) (p : Parameters) (t h : ℝ) :
    (step b p t h : Op n m g) * target b p t = target b p (t+h) := by
  rw [step, mul_assoc, show (target b p t : Op n m g)ᴴ * target b p t = 1 from
    (target_unitary b p t).1, mul_one]

theorem step_laboratory (p : Parameters) (t h : ℝ) :
    (step .laboratory p t h : Op n m g) = lab p h := by
  change lab p (t+h) * (lab p t)ᴴ = _
  rw [lab_star, ← lab_add, add_comm t, add_neg_cancel_right]

theorem step_interaction (p : Parameters) (t h : ℝ) :
    (step .interaction p t h : Op n m g) = free p (-(t+h)) * lab p h * free p t := by
  change interaction p (t+h) * (interaction p t)ᴴ = _
  rw [interaction, interaction, conjTranspose_mul, free_star, neg_neg, ← mul_assoc,
    mul_assoc _ (lab p (t+h)), lab_star, ← lab_add, add_comm t h, add_neg_cancel_right]

theorem permOp_target (b : Picture) (p : Parameters) (π : Equiv.Perm (Fin n)) (t : ℝ) :
    permOp π (target b p t : Op n m g) = target b p t := by
  cases b
  · exact permOp_lab _ _ _
  · exact permOp_interaction _ _ _

theorem permOp_star {B : Op n m g} {π : Equiv.Perm (Fin n)} (h : permOp π B = B) :
    permOp π Bᴴ = Bᴴ := by
  ext x y
  exact congrArg star (congrArg (fun M => M y x) h)

theorem permOp_step (b : Picture) (p : Parameters) (π : Equiv.Perm (Fin n)) (t h : ℝ) :
    permOp π (step b p t h : Op n m g) = step b p t h := by
  rw [step, map_mul, permOp_target, permOp_star (permOp_target b p π t)]

def AntisymmetricOn (pairs : Finset (Fin n × Fin n)) (ψ : Config n m g → ℂ) : Prop :=
  ∀ a ∈ pairs, ∀ x, ψ (x ∘ Equiv.swap a.1 a.2) = -ψ x

theorem preserves_swap {B : Op n m g} {i j : Fin n} (h : permOp (Equiv.swap i j) B = B)
    {ψ : Config n m g → ℂ} (hψ : ∀ x, ψ (x ∘ Equiv.swap i j) = -ψ x) :
    ∀ x, (B *ᵥ ψ) (x ∘ Equiv.swap i j) = -(B *ᵥ ψ) x := by
  simpa only [neg_one_mul] using mulVec_exchange B _ h ψ (-1)
    (by simpa only [neg_one_mul] using hψ)

theorem preserves_pairs {B : Op n m g} {pairs : Finset (Fin n × Fin n)}
    (h : ∀ a ∈ pairs, permOp (Equiv.swap a.1 a.2) B = B)
    {ψ : Config n m g → ℂ} (hψ : AntisymmetricOn pairs ψ) :
    AntisymmetricOn pairs (B *ᵥ ψ) :=
  fun a ha => preserves_swap (h a ha) (hψ a ha)

theorem preserves_fermions {B : Op n m g} (h : ∀ π, permOp π B = B)
    {ψ : Config n m g → ℂ} (hψ : Alternating ψ) : Alternating (B *ᵥ ψ) :=
  fun i j hij => preserves_swap (h _) (hψ i j hij)

theorem target_alternating (b : Picture) (p : Parameters) (t : ℝ)
    {ψ : Config n m g → ℂ} (hψ : Alternating ψ) :
    Alternating (target b p t *ᵥ ψ) :=
  preserves_fermions (fun π => permOp_target b p π t) hψ

theorem pullback_alternating (b : Picture) (p : Parameters) (t : ℝ)
    {ψ : Config n m g → ℂ} (hψ : Alternating ψ) :
    Alternating ((target b p t)ᴴ *ᵥ ψ) :=
  preserves_fermions (fun π => permOp_star (permOp_target b p π t)) hψ

theorem target_pullback (b : Picture) (p : Parameters) (t : ℝ) (ψ : Config n m g → ℂ) :
    target b p t *ᵥ ((target b p t)ᴴ *ᵥ ψ) = ψ := by
  rw [mulVec_mulVec, show (target b p t : Op n m g) * (target b p t)ᴴ = 1 from
    (target_unitary b p t).2, one_mulVec]

end CoulombDynamics.Model
