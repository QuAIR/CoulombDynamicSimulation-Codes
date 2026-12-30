module

public import CoulombDynamics.Leaf.Stages
public import CoulombDynamics.Leaf.Source
public import CoulombDynamics.Leaf.Dispatch

/-!
# Interface for one loaded leaf interval

One circuit must work simultaneously for every catalog, roster, and
multiplicity representable in the window. The input words contain the
metadata. The circuit is the identity on all disabled columns.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Execution CoulombDynamics.Frame CoulombDynamics.Model
open CoulombDynamics.Partition CoulombDynamics.Uniform
open scoped Classical

set_option synthInstance.maxSize 2048

namespace WindowSpec

variable {n m g w W S : ℕ} {V σ : Type}

def active (pack : (Fin n ⊕ σ) → V) (e : Fin W ↪ V) (i : Fin n) :=
  pack (.inl i) ∈ Set.range e

abbrev spectator (pack : (Fin n ⊕ σ) → V) (e : Fin W ↪ V) (m g : ℕ) :=
  Subsystem.Outside (active pack e) → Record m g

def head (m g w : ℕ) (hs : 0 < S) : Window.Array S w m g :=
  (⟨0,hs⟩,.inl (.inr (.inl ())))

theorem decoded (C : Catalog (Label n σ) V) (i : Fin n) :
    ∃ r, C.decode (C.pack (.inl i)) r = some (.inl i) :=
  ⟨_, (C.correct _ _ _).mpr ⟨rfl,rfl⟩⟩

variable [Fintype σ] [DecidableEq σ] [DecidableEq V]
  (C : Catalog (Label n σ) V) (e : Fin W ↪ V)

def generator (f : ℕ) (F : GeneratorTable n m g σ) (x : spectator C.pack e m g)
    (t : ℝ) : Matrix (Window.State C.pack e m g) (Window.State C.pack e m g) ℂ :=
  Subsystem.slice (Subsystem.separate (active C.pack e) (Record m g)) x (C.generator e f F t)

end WindowSpec

def WindowSpec (P : Overhead) : Prop :=
  ∀ {n m g q b Q G H S w t : ℕ} {p : Parameters} {T : ℝ} (z : FinalTime.Stage)
    (r : ScalarSample p T b) (h : 0 < r.beta) (hS : 0 < S),
    1 ≤ n → 1 ≤ m → 1 ≤ g → 32 ≤ q → q ≤ G → m ≤ 2^G → S ≤ G →
    G ≤ H → w ≤ H → b+t+2 ≤ w → Q ≤ H → n ≤ 2^H → g ≤ 2^H → r.records n ≤ 2^t →
    ∀ u δ : ℝ, Interval (z.span r h n m q) u δ →
      δ ≤ 1 / (2^24*((G:ℝ)+2)^6) → Height H u → Height H δ →
      ∃ a : Code (Window.Array S w m g ⊕ Fin (P H)),
        a.length ≤ P H ∧
        (∀ x : Bits (Window.Array S w m g), x (WindowSpec.head m g w hS) ≠ 1 →
          Sends (Code.compile a) (Sum.elim x 0) (Sum.elim x 0)) ∧
        ∀ {V : Type} [DecidableEq V] {W den slots : ℕ}
          (C : Catalog (Label n r.Replica) V) (e : Fin W ↪ V) (index : V → ℕ)
          (hslots : W ≤ slots) (hcap : slots ≤ S),
          W < 2^w → den < 2^w → den * W ≤ 8*r.records n →
          ∀ x : WindowSpec.spectator C.pack e m g,
          Clean ((Window.embedding C.pack C.decode e index (Source.src r w) 1 hslots hcap
            den m g (WindowSpec.decoded C)).trans (pad _ (Fin (P H))))
            (fun _ => True) (Code.compile a)
            (ordered (affine (WindowSpec.generator C e den (z.table r h n m g q) x) u δ) 1)
            (unitError Q)

end CoulombDynamics.Leaf
