module

public import CoulombDynamics.Leaf.TagSource
public import CoulombDynamics.Leaf.Constants

/-!
# Reading the scalar record count from the last prefix slot

The same integer controls the row field, the roster address width,
the energy scale and the bare divisor. Every replacement below returns
the same expression or rational word as the semantic construction.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf.Direct

open Matrix
open scoped Matrix.Norms.L2Operator

open CoulombDynamics.Execution CoulombDynamics.Model CoulombDynamics.Frame
open CoulombDynamics.Workspace.Borrow.Lookup.ReadCursor.Overlay
open CoulombDynamics.Uniform CoulombDynamics.Leaf.Formula
open CoulombDynamics.Leaf.Branch

variable {p : Parameters} {T : ℝ} {b n L m q w d s H : ℕ} {r : ScalarSample p T b}
  {X : Type*} {I : Type}

structure RecordCount (r : ScalarSample p T b) (n : ℕ) where
  value : ℕ
  correct : value = r.records n

namespace RecordCount

def fromColumn (y : Bank p.sources) (hy : y = slots r L) (hL : 2*r.records n ≤ 2^L) :
    RecordCount r n :=
  ⟨rowCount n y,rowCount_eq hy hL⟩

variable (c : RecordCount r n)

def drawWidth (q : ℕ) := Nat.clog 2 (c.value+1)*(q+1)

theorem drawWidth_eq (q : ℕ) :
    c.drawWidth q = Nat.clog 2 (r.records n+1)*(q+1) := by rw [drawWidth,c.correct]

def field (E : X → I → ℤ) (hr : r.records n ≤ 2^H) :
    NatField E (H+1) (fun _ => r.records n) :=
  (NatField.bounded E c.value (c.correct.le.trans hr)).congr (fun _ => c.correct)

theorem field_eq (E : X → I → ℤ) (hr : r.records n ≤ 2^H) :
    c.field E hr = NatField.bounded E (r.records n) hr := by
  rcases c with ⟨_,rfl⟩
  rfl

def word (f : ℕ → ℕ) (hf : f (r.records n) ≤ 2^H) :
    RationalWord H (f (r.records n) : ℝ) :=
  (RationalWord.nat (f c.value) ((congrArg f c.correct).le.trans hf)).congr
    (by rw [c.correct])

theorem word_eq (f : ℕ → ℕ) (hf : f (r.records n) ≤ 2^H) :
    c.word f hf = RationalWord.nat (f (r.records n)) hf := by
  rcases c with ⟨_,rfl⟩
  rfl

variable (hs : Shape r n m q w d s H)
include hs

def scale (E : X → I → ℤ) :
    Scalar E (physicalCost H) (fun _ => chosenScale (recordCount n r.Replica) m
      (bandsNeeded n m) q) := by
  have hh := chosenScale_binary (n:=n) (m:=m) (N:=r.records n) (L:=H) (d:=H)
    (by exact_mod_cast hs.records) (by exact_mod_cast hs.particles)
    (by exact_mod_cast hs.cutoff) q
  rw [scale_exact] at hh ⊢
  exact Scalar.of_word E ((c.word (fun k => scaleCode k m (bandsNeeded n m) q)
    (show scaleCode (r.records n) m (bandsNeeded n m) q ≤ 2^(64+H+4*H+3*q) by
      exact_mod_cast hh)).mono (by have := hs.degree; omega))

theorem scale_eq (E : X → I → ℤ) : c.scale hs E = hs.scale E := by
  rcases c with ⟨_,rfl⟩
  rfl

def divisor (h : 0 < r.beta) (E : X → I → ℤ) :
    Scalar E (physicalCost H)
      (fun _ => bareDivisor (recordCount n r.Replica) ((r.box h).cutoff m)) := by
  let hv : RationalWord 9 416 :=
    (RationalWord.nat (a:=9) 416 (by decide)).congr (by norm_num)
  let hc := RationalWord.cutoff r h hs.cutoff
  exact Scalar.of_word E (((hv.mul (c.word id hs.records)).mul hc).mono
    (by have := hs.samples; omega))

theorem divisor_eq (h : 0 < r.beta) (E : X → I → ℤ) :
    c.divisor hs h E = hs.divisor h E := by
  rcases c with ⟨_,rfl⟩
  rfl

end RecordCount
end CoulombDynamics.Leaf.Direct
