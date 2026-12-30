module

public import CoulombDynamics.Leaf.BandFormula
public import CoulombDynamics.Leaf.BuildGap
public import CoulombDynamics.Leaf.WalkClosed

/-!
# Readable chain data

A fixed input description supports every order and suffix of
the open inverse-energy walk. It is shared by all the branches
of the arithmetic construction.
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

variable {J : ℕ} {P : X → Pattern (Position q) J q} {D : X → ℝ} {u : X → ℕ}

structure Readable (E : X → I → ℤ) (b : ℕ) (P : X → Pattern (Position q) J q) where
  left : ∀ i, i < q → NatField E b (fun x => code ((P x).pair i).1)
  right : ∀ i, i < q → NatField E b (fun x => code ((P x).pair i).2)
  band : ∀ i, i < q → NatField E b (fun x => ((P x).band i).val)
  dir : ∀ i, i < q → Flag E b (fun x => (P x).dir i = 0)
  tag : ∀ i, i < q → Flag E b (fun x => (P x).tag i = 0)
  ctrl : ∀ i, i < q → NatField E b (fun x => ((P x).ctrl i).val)

structure Survey (E : X → I → ℤ) (m H b : ℕ) (P : X → Pattern (Position q) J q)
    (p₀ : Parameters) (M : X → Position q → Marker) (κ D : X → ℝ) where
  grid : FitsGrid m H
  marked : Marked E b M
  box : InBox E b p₀
  prefactor : Scalar E b κ
  scale : Scalar E b D
  read : Readable E b P
  bands : 1 ≤ J

theorem binarySize_bound (J : ℕ) : binarySize J ≤ 2*(J+1) := by
  rcases J with _|(_|J)
  · decide
  · decide
  · exact (binarySize_upper (q:=J+1) (by omega)).trans (by omega)

def payCost (J b : ℕ) := 16 * (2*(J+1)+1+(J+1)+b+4)

def Readable.payment (h : Readable E b P) {i : ℕ} (hi : i < q) :
    Scalar E (payCost J b) (fun x => pay (binarySize J) J ((P x).band i).val) :=
  (NatField.small E _ (binarySize_bound J)).pay (NatField.small E J le_rfl) (h.band i hi)

def Readable.mono (h : Readable E b P) (hb : b ≤ d) : Readable E d P :=
  ⟨fun i hi => (h.left i hi).mono hb,fun i hi => (h.right i hi).mono hb,
    fun i hi => (h.band i hi).mono hb,fun i hi => (h.dir i hi).mono hb,
    fun i hi => (h.tag i hi).mono hb,fun i hi => (h.ctrl i hi).mono hb⟩

def Survey.mono (h : Survey E m H b P p₀ M κ D) (hb : b ≤ d) : Survey E m H d P p₀ M κ D :=
  ⟨h.grid,h.marked.mono hb,h.box.mono hb,h.prefactor.mono hb,h.scale.mono hb,h.read.mono hb,
    h.bands⟩

def Survey.hits (h : Survey E m H b P p₀ M κ D) {i l : ℕ} (hi : i < q) (hl : l < q)
    (hw : Scalar E (windowCost J b) w) (s : ℕ) :
    Builds E a (pairCost q H s (windowCost J b))
      (fun x => hit (m:=m) s p₀ (κ x) (w x) true (M x) ((P x).pair i) l) := by
  have h' := h.mono (show b ≤ windowCost J b by unfold windowCost; omega)
  exact Builds.hit h'.grid h'.marked h'.box h'.prefactor hw (fun x => (P x).pair i)
    (h'.read.left i hi) (h'.read.right i hi) ⟨l,hl⟩ s true

end Walk
end CoulombDynamics.Leaf
