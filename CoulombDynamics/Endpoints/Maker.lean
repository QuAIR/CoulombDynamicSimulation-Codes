module

public import CoulombDynamics.Endpoints.BuiltParts

/-!
# Finite clock inputs to the local circuit constructors
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.FinalTime.Maker

open Model Execution CoulombDynamics.Frame CoulombDynamics.Uniform

open Workspace.Borrow
open Matrix Leaf

variable {g n m : ℕ} {p : Parameters} {T ε : ℝ}

def Short (C Q : ℕ) (p : Parameters) (T ε : ℝ) (S : (Config n m g → ℂ) → Prop)
    (v : Mode) (f u t : Overhead) : Type :=
  ∀ r : ScalarSample p T (roundingBits C (budgetLog n m T ε)), ∀ h : 0 < r.beta,
    ∀ z : Stage, z.Used r h n m →
      ∀ a δ : Fraction, Interval (z.span r h n m (frameOrder C (budgetLog n m T ε))) a.value δ.value →
      δ.value ≤ 1/(v.frequency f Q n:ℝ) → a.Fits (clockBits f Q) → δ.Fits (clockBits f Q) →
      Execution.Built S (ordered (affine (generator (z.table r h n m g
        (frameOrder C (budgetLog n m T ε)))) a.value δ.value) 1)
        (segmentError u Q (r.records n)) (v.storage n * u Q) ((n:ℝ)*u Q)
        (v.levels C n Q * u Q) n (t Q)

def LabelledMaker (g C : ℕ) (v : Mode) (f u t : Overhead) : Type :=
  ∀ n m : ℕ, ∀ p : Parameters, ∀ T ε : ℝ, Instance p n m C T ε →
    ∀ Q a, Tuned C a (budgetLog n m T ε) Q →
      Short C Q p T ε (Labelled (n:=n) (m:=m) (g:=g)) v f u t

def Borrowed (g C c : ℕ) (f u s t : Overhead) : Type :=
  ∀ n m : ℕ, ∀ p : Parameters, ∀ T ε : ℝ, Instance p n m C T ε →
    ∀ Q a, Tuned C a (budgetLog n m T ε) Q → s Q ≤ n →
    ∀ k, n ≤ c*k → ∀ hk : 2*k ≤ n,
      Short (m:=m) (g:=g) C Q p T ε (Paired (donors n k hk)) .borrowed f u t

end CoulombDynamics.FinalTime.Maker
