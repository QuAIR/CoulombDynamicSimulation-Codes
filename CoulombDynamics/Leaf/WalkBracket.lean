module

public import CoulombDynamics.Leaf.Walk
public import CoulombDynamics.Leaf.TraceBracket

/-!
# Disjoint subpaths of a cache walk

Both orders are evaluated using the child output as the next input.
The two observations commute with updates to the other footprint.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator

open CoulombDynamics.Model CoulombDynamics.Frame
open scoped Classical


namespace Walk

variable {α σ V β γ : Type*} {n m g s k l : ℕ} {pack : Label n σ → V} {t : Finset V}
  [Fintype β] [Fintype γ] {L : Lookup α pack t} {U W : Walk m α} {a b : ℝ}
  {X Y : Op n m g} {B : Scaled (Config n m g) β a X} {R T : Set ℕ}
  {A : Reel m → β}

def bracket (U W : Walk m α) (d : Fin 2) : Walk m α := fun x r =>
  if d = 0 then
    let y := W x r
    let z := U y.data y.address
    { z with polar := (z.polar.combine y.polar).times 2 }
  else
    let y := U x r
    let z := W y.data y.address
    { z with polar := (y.polar.combine z.polar).times (-2) }

def Reads (A : Reel m → β) (R : Set ℕ) :=
  ∀ {r u : Reel m}, (∀ i, i ∈ R → r i = u i) → A r = A u

variable {C : Scaled (Config n m g) γ b Y} {D : Reel m → γ}

theorem Realizes.bracket (h : Realizes L U B A R s k) (g : Realizes L W C D T s l)
    (hA : Reads A R) (hD : Reads D T) (ht : ∀ i, i ∈ R → i ∈ T → False) (d : Fin 2) :
    Realizes L (U.bracket W d) (B.bracket C) (fun r => (d,A r,D r)) (R ∪ T) s (k+l) := by
  intro x r
  fin_cases d
  · obtain ⟨y,hy,h₁,a₁,b₁⟩ := g x r
    let u := (W (L.velocity x) r).address
    obtain ⟨z,hz,h₂,a₂,b₂⟩ := h y u
    let v := (U (L.velocity y) u).address
    have e₁ : A u = A r := hA (fun i hi => a₁ i (ht i hi))
    have e₂ : D v = D u := hD (fun i hi => a₂ i (fun hi' => ht i hi' hi))
    rw [e₁] at b₂
    simp only [Walk.bracket,Fin.zero_eta,ite_true,h₁]
    refine ⟨z,hy.trans hz,h₂,fun i hi => (a₂ i (fun h => hi (.inl h))).trans
      (a₁ i (fun h => hi (.inr h))),?_⟩
    change _root_.CoulombDynamics.Leaf.Scaled.Trace _ _ _ _ (z,0,A v,D v) _
    rw [e₂]
    exact b₁.bracket_first b₂
  · obtain ⟨y,hy,h₁,a₁,b₁⟩ := h x r
    let u := (U (L.velocity x) r).address
    obtain ⟨z,hz,h₂,a₂,b₂⟩ := g y u
    let v := (W (L.velocity y) u).address
    have e₁ : D u = D r := hD (fun i hi => a₁ i (fun hi' => ht i hi' hi))
    have e₂ : A v = A u := hA (fun i hi => a₂ i (ht i hi))
    rw [e₁] at b₂
    simp only [Walk.bracket,Fin.mk_one,one_ne_zero,ite_false,h₁]
    refine ⟨z,hy.trans hz,h₂,fun i hi => (a₂ i (fun h => hi (.inr h))).trans
      (a₁ i (fun h => hi (.inl h))),?_⟩
    change _root_.CoulombDynamics.Leaf.Scaled.Trace _ _ _ _ (z,1,A v,D v) _
    rw [e₂]
    exact b₁.bracket_second b₂

end Walk
end CoulombDynamics.Leaf
