module

public import CoulombDynamics.Execution.ForLoop
public import CoulombDynamics.Endpoints.Compiler
public import CoulombDynamics.Endpoints.Subinterval

/-!
# Uniform streams for the three modes of a short evolution
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.FinalTime

open Model Execution CoulombDynamics.Frame CoulombDynamics.Uniform

open Workspace.Borrow
open Matrix Leaf

variable {g n m : ℕ} {p : Parameters} {T ε : ℝ}

def GeneratedShort (C Q : ℕ) (p : Parameters) (T ε : ℝ) (S : (Config n m g → ℂ) → Prop)
    (v : Mode) (f u t : Overhead) : Prop :=
  ∀ r : ScalarSample p T (roundingBits C (budgetLog n m T ε)), ∀ h : 0 < r.beta,
    ∀ z : Stage, z.Used r h n m →
      ∀ a δ : ℝ, Interval (z.span r h n m (frameOrder C (budgetLog n m T ε))) a δ →
      δ ≤ 1/(v.frequency f Q n:ℝ) → Height (clockBits f Q) a → Height (clockBits f Q) δ →
      Scheduled S (ordered (affine (generator (z.table r h n m g
        (frameOrder C (budgetLog n m T ε)))) a δ) 1)
        (segmentError u Q (r.records n)) (v.storage n * u Q) ((n:ℝ)*u Q)
        (v.levels C n Q * u Q) n (t Q)

def GeneratedLabelled (g C : ℕ) (v : Mode) (f u t : Overhead) : Prop :=
  ∀ n m : ℕ, ∀ p : Parameters, ∀ T ε : ℝ, Instance p n m C T ε →
    ∀ Q a, Tuned C a (budgetLog n m T ε) Q →
      GeneratedShort C Q p T ε (Labelled (n:=n) (m:=m) (g:=g)) v f u t

def GeneratedBorrowed (g C c : ℕ) (f u s t : Overhead) : Prop :=
  ∀ n m : ℕ, ∀ p : Parameters, ∀ T ε : ℝ, Instance p n m C T ε →
    ∀ Q a, Tuned C a (budgetLog n m T ε) Q → s Q ≤ n →
    ∀ k, n ≤ c*k → ∀ hk : 2*k ≤ n,
      GeneratedShort (m:=m) (g:=g) C Q p T ε (Paired (donors n k hk)) .borrowed f u t

variable {R x d r : ℕ} {F : ℝ → Op n m g} {a u δ G : ℝ} {S : (Config n m g → ℂ) → Prop}

theorem simulate_parts_walk (hF : Flow F) (hS : Sector S) (hR : 0 < R)
    (hp : ∀ i : ℕ, i < R → Scheduled S
      (ordered (affine F (u+i*(δ/R)) (δ/R)) 1) ε x G d n r) :
    Scheduled S (ordered (affine F u δ) 1) (R*ε) x (R*G) (R*d) n (R*r+1+r+1) := by
  let U (i : ℕ) := ordered (affine F u δ) ((i:ℝ)/R)
  let V (i : ℕ) := ordered (affine F (u+i*(δ/R)) (δ/R)) 1
  have h := hF.affine u δ
  have h₁ : U R = ordered (affine F u δ) 1 := by
    simp only [U, div_self (by exact_mod_cast hR.ne' : (R:ℝ) ≠ 0)]
  rw [← h₁]
  refine Scheduled.repeatShort U V (by simp [U]) (fun _ _ => h.unitary _)
    (fun _ _ => h.preserves hS _) ?_ hp
  intro i _
  dsimp only [U,V]
  rw [affine_ordered hF.continuous hF.skew u δ]
  dsimp only
  rw [show u+δ*(i/R) = u+i*(δ/R) by ring, ← Matrix.mul_assoc,
    affine_step hF.continuous hF.skew,Nat.cast_succ]
  congr 2
  ring

variable {C c : ℕ} {v : Mode} {f b s t : Overhead}

theorem GeneratedLabelled.basic (h : GeneratedLabelled g C v f b t) : LabelledSteps g C v f b := by
  intro n m p T ε hi Q a ht y hy z hz u δ hδ hs hu hd
  exact (h n m p T ε hi Q a ht y hy z hz u δ hδ hs hu hd).depth

theorem GeneratedBorrowed.basic (h : GeneratedBorrowed g C c f b s t) :
    BorrowedSteps g C c f b s := by
  intro n m p T ε hi Q a ht hl k hk hk' y hy z hz u δ hδ hs hu hd
  exact (h n m p T ε hi Q a ht hl k hk hk' y hy z hz u δ hδ hs hu hd).depth

end CoulombDynamics.FinalTime
