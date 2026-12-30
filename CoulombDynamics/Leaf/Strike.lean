module

public import CoulombDynamics.Leaf.Register

/-!
# Applying a successful geometry test to cached records

A transfer changes the indicated momentum coordinates and one
index. The cutoff test keeps every cached vector inside the cube,
including a rejected zero displacement.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator

open CoulombDynamics.Model CoulombDynamics.Frame
open scoped Classical


open CoulombDynamics.Leaf.Expr
namespace Walk
variable {I : Type} {m q k a b : ℕ}
  {σ : I → ℤ} {c d : Script I (Register q)} {U W : Walk m (Position q)}
  {x : Position q → Lattice} {r : Reel m} {z : Memo q}

abbrev Pair (q : ℕ) := Position q × Position q

def strike (i : Fin q) (e : Pair q) (pair : Bool)
    (f : (Position q → Lattice) → TransferCoins m → Impact m) : Walk m (Position q) :=
  fun x r =>
    let a := f x (r i.val)
    ⟨displace x e pair a.shift,Function.update r i.val ((r i.val).1,a.index),a.polar⟩

theorem Legal.displace (h : Legal m x) (e : Pair q) (pair : Bool) (v : Lattice)
    (h₁ : boxRadius (x e.1 + v) ≤ m) (h₂ : pair → boxRadius (x e.2 - v) ≤ m) :
    Legal m (Leaf.displace x e pair v) := by
  intro a
  by_cases ha : a = e.1
  · subst a
    by_cases hb : e.1 = e.2
    · cases pair
      · simpa [Leaf.displace,impulse] using h₁
      · simpa [Leaf.displace,impulse,hb] using h e.2
    · cases pair <;> simp [Leaf.displace,impulse,hb,h₁]
  · by_cases hb : a = e.2
    · subst a
      cases pair
      · simpa [Leaf.displace,impulse,ha] using h e.2
      · simpa [Leaf.displace,impulse,ha,sub_eq_add_neg] using h₂ rfl
    · cases pair <;> simpa [Leaf.displace,impulse,ha,hb] using h a

def blow (s : ℕ) (p : Parameters) (κ w : ℝ) (on : Bool)
    (M : Position q → Marker) (e : Pair q) (x : Position q → Lattice)
    (t : TransferCoins m) :=
  (Marker.geometry M x e).impact κ w ((p.side*w)^2) on
    (Polar.flux s p.side⁻¹ (M e.2).charge (M e.2).location) t

theorem blow_legal (s : ℕ) (p : Parameters) (κ w : ℝ) (on : Bool)
    (M : Position q → Marker) (e : Pair q) (t : TransferCoins m) (h : Legal m x) :
    Legal m (displace x e (M e.2).electron (blow s p κ w on M e x t).shift) := by
  unfold blow
  rcases (Marker.geometry M x e).shift_fits κ w ((p.side*w)^2) on
      (Polar.flux s p.side⁻¹ (M e.2).charge (M e.2).location) t with he|he
  · rwa [he,displace_zero]
  · exact h.displace e _ _ he.2.2.2.1.1 he.2.2.2.1.2

theorem hit_eq (s : ℕ) (p : Parameters) (κ w : ℝ) (on : Bool)
    (M : Position q → Marker) (e : Pair q) (i : Fin q) :
    hit (m:=m) s p κ w on M e i.val =
      if (M e.1).allowed (M e.2) then
        strike i e (M e.2).electron (blow s p κ w on M e)
      else stop := by
  funext x r
  by_cases ha : (M e.1).allowed (M e.2)
  · simp [hit,localEvent,ha,strike,blow]
  · simp [hit,localEvent,ha,stop]

end Walk
end CoulombDynamics.Leaf
