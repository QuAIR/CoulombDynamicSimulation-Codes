module

public import CoulombDynamics.Endpoints.Flow
public import CoulombDynamics.Execution.Rename

/-!
# Arbitrary specified disjoint pairs

The caller may list their records in any order. In the canonical
numbering, the pledged pairs are the last complete pairs. If the number
of records is odd, the single trailing record is untouched.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.FinalTime

open Model Execution

open Workspace.Borrow
variable {n m g k w d : ℕ} {p : Parameters} {T ε G : ℝ}

/-- A disjoint family of pairs is a single injection on both endpoints. -/
abbrev Pairing (n k : ℕ) := Fin k × Bool ↪ Fin n

def donors (n k : ℕ) (hk : 2*k ≤ n) : Pairing n k :=
  pairs (2 * (n/2-k)) (by omega)

theorem pairing_bound (e : Pairing n k) : 2*k ≤ n := by
  have h := Fintype.card_le_of_injective _ e.injective
  simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] at h
  omega

theorem commute_swap (π : Equiv.Perm (Fin n)) (a b i : Fin n) :
    Equiv.swap a b (π.symm i) = π.symm (Equiv.swap (π a) (π b) i) := by
  simp only [Equiv.swap_apply_def, Equiv.symm_apply_eq,apply_ite π.symm,π.symm_apply_apply]

theorem paired_number (f e : Pairing n k) (π : Equiv.Perm (Fin n)) (he : ∀ x, π (f x) = e x)
    {ψ : Config n m g → ℂ} (hψ : Paired e ψ) : Paired f (ψ ∘ relabel π) := by
  intro j x
  change ψ ((x ∘ Equiv.swap (f (j,false)) (f (j,true))) ∘ π.symm) = -ψ (x ∘ π.symm)
  rw [← hψ j (x ∘ π.symm)]
  congr 1
  funext i
  simp only [Function.comp_apply,commute_swap,he]

theorem arbitrary_pairs (f e : Pairing n k)
    (h : AtDepth (Paired f) (lab p T : Op n m g) ε w G d) :
    AtDepth (Paired e) (lab p T : Op n m g) ε w G d := by
  obtain ⟨π,hπ⟩ := Equiv.Perm.exists_extending_pair f e f.injective e.injective
  exact h.number π (permOp_lab _ _ _) (fun _ hψ => paired_number _ _ _ hπ hψ)

end CoulombDynamics.FinalTime
