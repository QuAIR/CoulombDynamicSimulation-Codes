module

public import CoulombDynamics.Workspace.Borrow.PairSpace
public import CoulombDynamics.Workspace.FreePrecision

/-!
# Exchange laws of the ideal intermediate states

A prefix of either rounded schedule preserves every specified negative
swap eigenspace. This includes the reverse change of frame.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.FinalTime

open Model Execution CoulombDynamics.Frame

open Fermion Workspace.Borrow Matrix
open scoped Matrix.Norms.L2Operator

variable {n m g : ℕ} {σ I : Type}

def Labelled (_ : Config n m g → ℂ) := True

def Sector (S : (Config n m g → ℂ) → Prop) : Prop :=
  ∀ A : Op n m g, (∀ π, permOp π A = A) → ∀ ψ, S ψ → S (A *ᵥ ψ)

theorem Sector.all : Sector (Labelled (n:=n) (m:=m) (g:=g)) :=
  fun _ _ _ _ => trivial

theorem Sector.fermions : Sector (n:=n) (m:=m) (g:=g) Alternating :=
  fun _ h _ hψ => preserves_fermions h hψ

theorem Sector.pairs (e : I × Bool ↪ Fin n) :
    Sector (m:=m) (g:=g) (Paired e) :=
  fun _ h _ hψ => Respects.apply (fun _ => h _) hψ

structure Flow (F : ℝ → Op n m g) : Prop where
  continuous : Continuous F
  skew : ∀ t, (F t)ᴴ = -F t
  exchange : ∀ π t, permOp π (F t) = F t

variable {F : ℝ → Op n m g} {S : (Config n m g → ℂ) → Prop}

theorem Flow.unitary (h : Flow F) (t : ℝ) :
    ordered F t ∈ unitaryGroup _ ℂ := ordered_unitary h.continuous h.skew _

theorem Flow.permute (h : Flow F) (π : Equiv.Perm (Fin n)) (t : ℝ) :
    permOp π (ordered F t) = ordered F t :=
  permOp_ordered h.continuous h.skew (h.exchange π) _

theorem Flow.preserves (h : Flow F) (hS : Sector S) (t : ℝ) (ψ) (hψ : S ψ) :
    S (ordered F t *ᵥ ψ) :=
  hS _ (fun π => h.permute π _) _ hψ

theorem Flow.reverses (h : Flow F) (hS : Sector S) (t : ℝ) (ψ) (hψ : S ψ) :
    S ((ordered F t)ᴴ *ᵥ ψ) :=
  hS _ (fun π => permOp_star (h.permute π _)) _ hψ

variable [Fintype σ]

def generator (A : GeneratorTable n m g σ) (t : ℝ) := ∑ s, A s t

theorem table_flow {A : GeneratorTable n m g σ} {q w : ℕ} {ξ t : ℝ}
    (hA : Dense w q ξ t A) (he : Equivariant A) : Flow (generator A) where
  continuous := continuous_finsetSum _ (fun s _ => hA.continuous s)
  skew t := by simp only [generator,conjTranspose_sum,hA.skew,Finset.sum_neg_distrib]
  exchange π t := by
    rw [generator,map_sum]
    exact Fintype.sum_equiv (renameLabel π).finsetCongr _ _ (fun s => he π s t)

theorem kinetic_exchange (κ t : ℝ) (π : Equiv.Perm (Fin n)) :
    permOp π (evolve (Frame.kinetic (energy κ)) t : Op n m g) =
      evolve (Frame.kinetic (energy κ)) t := by
  rw [evolve_kinetic]
  ext x y
  rw [permOp_apply,diagonal_apply,diagonal_apply]
  have hh : x ∘ π = y ∘ π ↔ x = y :=
    (relabel (m:=m) (g:=g) π).symm.injective.eq_iff
  simp only [perm_energy,hh]

end CoulombDynamics.FinalTime
