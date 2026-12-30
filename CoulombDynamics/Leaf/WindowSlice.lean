module

public import CoulombDynamics.Leaf.Reports

/-!
# Restricting a cache query to one interval

The trace selects a new global configuration. Every electronic
label outside the roster retains its previous value. This identifies
the output with the same fixed spectator in the local tensor slice.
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


namespace WindowSpec

variable {V : Type} [DecidableEq V] {W slots R : ℕ} {u δ : ℝ}
  (C : Catalog (Label n r.Replica) V) (e : Fin W ↪ V)

abbrev Local (m g : ℕ) := Window.State C.pack e m g
abbrev Rest (m g : ℕ) := spectator C.pack e m g

def split (m g : ℕ) : Config n m g ≃ Local C e m g × Rest C e m g :=
  Subsystem.separate (active C.pack e) (Record m g)

def code (index : V → ℕ) (hslots : W ≤ slots) (hS : slots ≤ w) (den R m g : ℕ) :=
  Window.embedding C.pack C.decode e index (Source.src r R) 1 hslots hS den m g (decoded C)

variable (index : V → ℕ) (hslots : W ≤ slots) (hS : slots ≤ w) (den : ℕ)
    (x : Config n m g) (i : Fin (2^d)) (j : Fin (2^s)) (a : Path z w n m q)

def branch : Branch z r n m g q w d s where
  V := V
  eqV := inferInstance
  count := W
  den := den
  catalog := C
  embedding := e
  config := x
  clock := i
  ticket := j
  path := a

def storage (hp : 0 < slots) (hr : W < 2^R) (hd : den < 2^R) :
    Branch.WindowData R (branch C e den x i j a) :=
  ⟨index,slots,hslots,hS,hp,hr,hd⟩

theorem storage_array (hp : 0 < slots) (hr : W < 2^R) (hd : den < 2^R)
    (y : Config n m g) :
    (storage C e index hslots hS den x i j a hp hr hd).array y =
      code C e index hslots hS den R m g ((split C e m g y).1) := rfl

omit [DecidableEq V] in
theorem same_rest {t : Finset (Fin W)} {x y : Config n m g}
    (h : Respects C.pack (t.map e) x y) :
    (split C e m g y).2 = (split C e m g x).2 := by
  funext i
  apply h.outside
  intro hi
  obtain ⟨j,_,he⟩ := Finset.mem_map.mp hi
  exact i.property ⟨j,he⟩

end WindowSpec
end CoulombDynamics.Leaf
