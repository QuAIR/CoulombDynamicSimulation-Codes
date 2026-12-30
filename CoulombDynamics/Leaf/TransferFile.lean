module

public import CoulombDynamics.Leaf.EngineArchive
public import CoulombDynamics.Leaf.PolynomialArchive
public import CoulombDynamics.Leaf.Labelled

/-!
# Bounded files independent of the target circuit

A delivered file keeps its size certificate. Its replay requires no
reference to the original circuit, the path family or the script.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf.Timer

open Matrix
open scoped Matrix.Norms.L2Operator

open CoulombDynamics.Execution

structure Delivery (D : Type) [Fintype D] [Address D] [DecidableEq D]
    (q k a b t u s limit : ℕ) where
  file : File D q b
  fits : file.Fits a t u s
  charged : ∀ mask : D → Bool,
    file.space a t u s + File.visits (file.decode a t u s) (width q k a b t u s) +
      ((file.replay k a t u s).protect.check s mask).budget ≤ limit

variable {D : Type} [Fintype D] [Address D] [DecidableEq D] {q k a b t u s limit : ℕ}
  {A : RawScheme D (width q k a b t u s)}

def Delivery.read (x : Delivery D q k a b t u s limit) := x.file.replay k a t u s

def Archive.send (x : Archive q k a b t u s A)
    (h : File.expense (Fintype.card D) q k a b t u s ≤ limit) :
    Delivery D q k a b t u s limit :=
  ⟨x.file,x.fits,fun mask => (x.charged mask).trans h⟩

@[simp] theorem Archive.read_send (x : Archive q k a b t u s A)
    (h : File.expense (Fintype.card D) q k a b t u s ≤ limit) :
    (x.send h).read = A := x.exact_eq

end CoulombDynamics.Leaf.Timer
