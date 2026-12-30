module

public import CoulombDynamics.Leaf.BuildStrike
public import CoulombDynamics.Leaf.BuildSelect

/-!
# Compiling the canonical edge check

Source metadata and electronic ordinals are read through scalar
and Boolean formulas. The ordering convention uses the original
ordinals, independent of which cache slots contain the electrons.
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

structure Marked (E : X → I → ℤ) (b : ℕ) (M : X → Position q → Marker) where
  electron : ∀ i, Flag E b (fun x => (M x i).electron)
  ordinal : ∀ i, NatField E b (fun x => (M x i).ordinal)
  charge : ∀ i, Scalar E b (fun x => (M x i).charge)
  location : ∀ i j, Scalar E b (fun x => (M x i).location j)

structure InBox (E : X → I → ℤ) (b : ℕ) (p : Parameters) where
  side : Scalar E b (fun _ => p.side)
  beta : Scalar E b (fun _ => p.side⁻¹)

def Marked.mono (h : Marked E b M) (he : b ≤ d) : Marked E d M :=
  ⟨fun i => (h.electron i).mono he,fun i => (h.ordinal i).mono he,
    fun i => (h.charge i).mono he,fun i j => (h.location i j).mono he⟩

def InBox.mono (h : InBox E b p₀) (he : b ≤ d) : InBox E d p₀ :=
  ⟨h.side.mono he,h.beta.mono he⟩

def Marked.allowed (h : Marked E b M) (e : Pair q) :
    Flag E (4*b+9) (fun x => (M x e.1).allowed (M x e.2)) :=
  ((h.electron e.1).and ((h.electron e.2).imp ((h.ordinal e.1).lt
    (h.ordinal e.2)))).mono (by omega)

def Marked.feed (h : Marked E b M) (hp : InBox E b p₀)
    (hk : Scalar E b κ) (hw : Scalar E b w) (i : Position q) :
    { F : Feed I // F.Fits (4*b+10) ∧ ∀ x, F.Matches (E x) p₀ (κ x) (w x) (M x i) } := by
  obtain ⟨B,hB,hb⟩ := (hp.side.mul hw).pow 2
  obtain ⟨K,hK,hk⟩ := hk
  obtain ⟨D,hD,hw⟩ := hw
  obtain ⟨V,hV,hv⟩ := hp.beta
  obtain ⟨C,hC,hc⟩ := h.charge i
  obtain ⟨T,hT,ht⟩ := h.electron i
  let Y j := (h.location i j).val
  have hY j := (h.location i j).property.1
  have hy j := (h.location i j).property.2
  refine ⟨⟨T,K,D,B,V,C,Y⟩,?_,?_⟩
  · exact ⟨by dsimp; omega,by dsimp; omega,by dsimp; omega,by dsimp; omega,
      by dsimp; omega,by dsimp; omega,fun i => (hY i).trans (by omega)⟩
  · exact fun x => ⟨ht x,hk x,hw x,hb x,hv x,hc x,fun j => hy j x⟩

def hitCost (H s b : ℕ) := strikeCost H s (4*b+10) + 13 + 24*(4*b+9)+84

def Builds.fixed_hit (hg : FitsGrid m H) (hm : Marked E b M) (hp : InBox E b p₀)
    (hk : Scalar E b κ) (hw : Scalar E b w) (e : Pair q) (i : Fin q) (s : ℕ)
    (on : Bool) :
    Builds E a (hitCost H s b) (fun x => hit (m:=m) s p₀ (κ x) (w x) on (M x) e i.val) := by
  obtain ⟨F,hf,he⟩ := hm.feed hp hk hw e.2
  have hu := Builds.strike (a:=a) e i s hg on F hf he
  exact (hu.branch (Builds.stop _ _) (hm.allowed e)).congr (fun x => (hit_eq _ _ _ _ _ _ _ i).symm)

end Walk
end CoulombDynamics.Leaf
