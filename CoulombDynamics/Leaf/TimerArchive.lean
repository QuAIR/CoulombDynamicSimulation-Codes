module

public import CoulombDynamics.Leaf.FileWork

/-!
# A certified file for a circuit-valued driver

The archive retains just four numerical pages and the script length.
Reading the file determines every gate of the raw evaluator. The
proof fields record exact equality and a resource bound.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf.Timer

open Matrix
open scoped Matrix.Norms.L2Operator

open CoulombDynamics.Model CoulombDynamics.Frame
open CoulombDynamics.Execution CoulombDynamics.Workspace
open CoulombDynamics.Leaf.Formula CoulombDynamics.Leaf.Expr

structure Archive {D : Type} [Fintype D] [Address D] [DecidableEq D]
    (q k a b t u s : ℕ) (A : RawScheme D (width q k a b t u s)) where
  file : File D q b
  fits : file.Fits a t u s
  exact_eq : file.replay k a t u s = A
  charged : ∀ mask : D → Bool,
    file.space a t u s + File.visits (file.decode a t u s) (width q k a b t u s) +
      ((file.replay k a t u s).protect.check s mask).budget ≤
        File.expense (Fintype.card D) q k a b t u s

namespace Archive

variable {X : Type*} {D : Type} {q J a b j k w : ℕ} {x : X → Bits D}
  {P : X → Pattern (Position q) J q}

variable {m t u s : ℕ} {U : X → Walk m (Position q)}
  {v : X → Position q → Lattice} {r : X → Reel m} {Y : X → Bits D} {ticket : X → ℕ}

variable [Fintype D] [Address D] [DecidableEq D]

variable (h : ∀ i : Fin q, Walk.Readable (state x P i.val) a P)
    (hq : q ≤ 2^k) (hm : Walk.limit m q ≤ 2^k)
    (hp : Walk.Builds (state x P q) 0 b U)
    (hv : ∀ i, Walk.Legal m (v i))
    (hr : ∀ j, Integer (state x P q) t (fun i => Walk.store (v i) (r i) 0 j))
    (hy : ∀ z : X → Memo q, Bus (finalState x P U v r z) u Y)
    (ht : ∀ z : X → Memo q, NatField (finalState x P U v r z) u ticket)
    (s : ℕ)

def record : Archive q k a b t u s (drive h hq hm hp hv hr hy ht s).val := by
  let e := Snapshot.capture h hp hr hy ht s
  refine ⟨e.emit,File.fits_emit e,?_,?_⟩
  · rw [Snapshot.replay_emit]
    exact Snapshot.replay_capture h hq hm hp hv hr hy ht s
  · intro mask
    exact File.expense_le e k mask ((Snapshot.verified h hq hm hp hv hr hy ht s).1 mask)

variable {s : ℕ} {A : RawScheme D (width q k a b t u s)} (z : Archive q k a b t u s A)

def replay : RawScheme D (width q k a b t u s) := z.file.replay k a t u s

@[simp] theorem replay_eq : z.replay = A := z.exact_eq

def deliver {P : RawScheme D (width q k a b t u s) → Prop} (hA : P A) : { B // P B } :=
  ⟨z.replay,by rw [replay_eq]; exact hA⟩

@[simp] theorem deliver_eq {P : RawScheme D (width q k a b t u s) → Prop} (hA : P A) :
    z.deliver hA = ⟨A,hA⟩ := Subtype.ext z.replay_eq

end Archive
end CoulombDynamics.Leaf.Timer
