module

public import CoulombDynamics.Uniform.Stream.Visit
public import CoulombDynamics.Uniform.Stream.VisitCost

/-!
# Numerical cursor costs at the actual emitting interface
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Uniform.Navigation

open Machine CoulombDynamics.Uniform.Stream CoulombDynamics.Uniform.Stream.Cursor

open Walk
variable {α β : Type} {n v r d w z : ℕ} {p : List α} {s : Stream α}

/-- One visit measured against the indexed stream interface. The cost
of producing the chosen child and of transforming a local label can be
charged separately. All arithmetic on the traversal path is included. -/
def Covers (d w : ℕ) (q : Result α) (e : Dispatch α) :=
  q.event = e ∧ steps q + e.access ≤ (e.access+1)*(factor program + 1) ∧
    scratch w q ≤ (d+1)*(factor program*(w+1))

theorem priced {q : Result α} {B : ℕ} {e : Dispatch α} (h : Safe B d q e) (w : ℕ) :
    Covers d w q e := by
  refine ⟨h.correct,(Nat.add_le_add_right (time_limit h) _).trans ?_,space_limit h w⟩
  rw [Nat.succ_mul,Nat.mul_succ]
  omega

theorem large (v r d : ℕ) :
    radix v r ^ (d+1+2) ≤ 2^(3*cursorBits v r d) := by
  rw [radix,cursorBits,← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by nlinarith)

theorem access (x : Walk n r d p) (f : Port x.code) (v : ℕ)
    (hw : cursorBits v r d ≤ w) (rev : Bool) (hz : z < 2^w) :
    let code := if rev then x.code.reverse else x.code
    Covers (d+1) (3*w) (visit (3*w) (radix v r) code z) (f.ask (radix v r) rev z) := by
  have hB : 2 ≤ radix v r := by have := radix_gt v r; omega
  have h₁ := (large v r d).trans (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_left 3 hw))
  have h₂ : z ≤ 2^(3*w) := hz.le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have ht : (if rev then x.code.reverse else x.code).Fits r d := by
    split
    · exact x.reverse.bound.fits
    exact x.bound.fits
  intro code
  rw [f.correct]
  exact priced (visit_safe hB (within_dispatch ht _ _).nodes h₁ h₂) _

/-- The arithmetic works on the actual cursor at every step, including
idle visits, a terminal zero cursor and writes to arbitrary consumers. -/
theorem at_step (x : Walk n r d p) (hv : n ≤ v) (f : Port x.code)
    (idle : α) (consume : β → α → β) (init : β) (j : ℕ) :
    let z := (Paced.run f (radix v r) idle consume j init).2
    let w := 3*cursorBits v r d
    Covers (d+1) w (visit w (radix v r) x.code z) (f.read (radix v r) z) :=
  access x f v le_rfl false (Paced.bounded x hv f idle consume init j)

theorem bill {W : Type} {k b : ℕ} {q : Result α} {e : Dispatch α}
    (h : Covers d w q e) (u : Option (Rotation.Source W)) :
    steps q + e.access + Meter.renderCost b u + k ≤
      Meter.pay b (factor program) k e.access u :=
  Nat.add_le_add_right (Nat.add_le_add_right h.2.1 _) _

end CoulombDynamics.Uniform.Navigation
