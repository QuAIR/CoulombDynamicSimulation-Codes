module

public import CoulombDynamics.Leaf.Shape
public import CoulombDynamics.Leaf.RationalWord

/-!
# Exact rational formulas for physical constants

The scale and both kinetic prefactors have short rational
representations. Only the time of the current step depends on
the clock register.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator

open CoulombDynamics.Model CoulombDynamics.Frame
open scoped Classical


open CoulombDynamics.Execution CoulombDynamics.Workspace CoulombDynamics.Leaf.Formula
open CoulombDynamics.Partition CoulombDynamics.Leaf.Rates
set_option synthInstance.maxSize 2048

variable {n m g q b w d s : ℕ} {z : FinalTime.Stage} {p : Parameters} {T : ℝ}
  {r : ScalarSample p T b}


open CoulombDynamics.Uniform

variable {H : ℕ} {X : Type*} {I : Type} {E : X → I → ℤ}

def Formula.constantCost (H : ℕ) := 5*(H+2)+18

def Formula.Scalar.of_word (E : X → I → ℤ) {u : ℝ} (h : RationalWord H u) :
    Scalar E (constantCost H) (fun _ => u) := by
  let t := (Integer.literal E h.word.num h.size.2.1).scalar.div
    (NatField.bounded E h.word.den h.size.2.2).scalar
  exact (t.mono (show _ ≤ constantCost H by unfold constantCost; omega)).congr
    (fun _ => h.sound)

namespace Branch

def physicalCost (H : ℕ) := constantCost (64+8*H)

namespace Shape

variable (hs : Shape r n m q w d s H) (h : 0 < r.beta)
include hs

def box (E : X → I → ℤ) : Walk.InBox E (physicalCost H) (r.box h) := by
  have hb := (RationalWord.beta r).mono (show b ≤ 64+8*H by have := hs.samples; omega)
  refine ⟨Scalar.of_word E hb.inv,?_⟩
  rw [r.box_inverse]
  exact Scalar.of_word E hb

def kappa (E : X → I → ℤ) :
    Scalar E (physicalCost H) (fun _ => r.kappa) :=
  Scalar.of_word E ((RationalWord.kappa r).mono (by have := hs.samples; omega))

def scale (E : X → I → ℤ) :
    Scalar E (physicalCost H) (fun _ => chosenScale (recordCount n r.Replica) m
      (bandsNeeded n m) q) := by
  have hh := chosenScale_binary (n:=n) (m:=m) (N:=r.records n) (L:=H) (d:=H)
    (by exact_mod_cast hs.records) (by exact_mod_cast hs.particles)
    (by exact_mod_cast hs.cutoff) q
  rw [scale_exact] at hh ⊢
  exact Scalar.of_word E ((RationalWord.nat _ (show scaleCode (r.records n) m
    (bandsNeeded n m) q ≤ 2^(64+H+4*H+3*q) by exact_mod_cast hh)).mono
    (by have := hs.degree; omega))

def divisor (E : X → I → ℤ) :
    Scalar E (physicalCost H)
      (fun _ => bareDivisor (recordCount n r.Replica) ((r.box h).cutoff m)) := by
  let hv : RationalWord 9 416 :=
    (RationalWord.nat (a:=9) 416 (by decide)).congr (by norm_num)
  let hc := RationalWord.cutoff r h hs.cutoff
  exact Scalar.of_word E (((hv.mul (RationalWord.nat _ hs.records)).mul hc).mono
    (by have := hs.samples; omega))

end Shape

end Branch
end CoulombDynamics.Leaf
