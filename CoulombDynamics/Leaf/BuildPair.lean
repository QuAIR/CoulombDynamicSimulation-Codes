module

public import CoulombDynamics.Leaf.BuildHit

/-!
# Dynamic edge endpoints

A pair of bounded binary selectors is decoded by two nested
loops. Each loop sets exactly one guard. The number of
fragments is quadratic in the maximum support size.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator

open CoulombDynamics.Model CoulombDynamics.Frame
open scoped Classical



open CoulombDynamics.Leaf.Expr CoulombDynamics.Leaf.Formula
namespace Walk

variable {X : Type*} {I : Type} {E : X → I → ℤ} {a b d j m q : ℕ}
  {U W : X → Walk m (Position q)} {A : X → Prop} {p : X → Polar} {v : X → ℝ}

variable {H s : ℕ} {M : X → Position q → Marker} {p₀ : Parameters} {κ w : X → ℝ}

def code (r : Position q) := 2*r.1.val + if r.2 then 1 else 0

def codeCount (q : ℕ) := 2*binarySize (q+1)

theorem code_lt (r : Position q) : code r < codeCount q := by
  have hr : r.1.val < binarySize (q+1) := r.1.isLt
  unfold code codeCount
  split <;> omega

theorem codeCount_le (q : ℕ) : codeCount q ≤ 4*(q+1) := by
  cases q with
  | zero => decide
  | succ q =>
    have := binarySize_upper (q:=q+1) (by omega)
    unfold codeCount
    omega

def whereAt (q i : ℕ) : Position q :=
  (⟨(i/2)%binarySize (q+1),Nat.mod_lt _ ((Nat.zero_lt_succ _).trans_le
    (binarySize_ge _))⟩,decide (i%2=1))

@[simp] theorem whereAt_code (r : Position q) : whereAt q (code r) = r := by
  rcases r with ⟨i,u⟩
  have hi : i.val < binarySize (q+1) := i.isLt
  have h₁ : code (i,u) / 2 = i.val := by cases u <;> simp [code]; omega
  apply Prod.ext
  · exact Fin.ext (by dsimp [whereAt]; rw [h₁,Nat.mod_eq_of_lt hi])
  · cases u <;> simp [code,whereAt]

def selectCost (n d b : ℕ) := n*(d+24*b+24*n+102)

def pairCost (q H s b : ℕ) :=
  selectCost (codeCount q) (selectCost (codeCount q) (hitCost H s b) b) b

def Builds.hit (hg : FitsGrid m H) (hm : Marked E b M) (hp : InBox E b p₀)
    (hk : Scalar E b κ) (hw : Scalar E b w) (e : X → Pair q)
    (h₁ : NatField E b (fun x => code (e x).1))
    (h₂ : NatField E b (fun x => code (e x).2)) (i : Fin q) (s : ℕ)
    (on : Bool) :
    Builds E a (pairCost q H s b)
      (fun x => Walk.hit (m:=m) s p₀ (κ x) (w x) on (M x) (e x) i.val) := by
  let F := fun u v x => Walk.hit (m:=m) s p₀ (κ x) (w x) on (M x)
    (whereAt q u,whereAt q v) i.val
  have h (u : ℕ) := Builds.choose (a:=a) (F u) h₂
    (fun v _ => Builds.fixed_hit hg hm hp hk hw (whereAt q u,whereAt q v) i s on)
    (fun x => code_lt (e x).2)
  refine (Builds.choose (fun u x => F u (code (e x).2) x) h₁
    (fun u _ => h u) (fun x => code_lt (e x).1)).congr ?_
  intro x
  simp [F]

end Walk
end CoulombDynamics.Leaf
