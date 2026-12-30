module

public import CoulombDynamics.Leaf.WindowSpec
public import CoulombDynamics.Execution.PrintableGates

/-!
# One printable gate list for every admissible window input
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

def PrintWindow (P : Overhead) : Prop :=
  ∀ {n m g q b Q G H S w t : ℕ} {p : Parameters} {T : ℝ} (z : FinalTime.Stage)
    (r : ScalarSample p T b) (h : 0 < r.beta) (hS : 0 < S),
    1 ≤ n → 1 ≤ m → 1 ≤ g → 32 ≤ q → q ≤ G → m ≤ 2^G → S ≤ G →
    G ≤ H → w ≤ H → b+t+2 ≤ w → Q ≤ H → n ≤ 2^H → g ≤ 2^H → r.records n ≤ 2^t →
    ∀ u δ : ℝ, Interval (z.span r h n m q) u δ →
      δ ≤ 1 / (2^24*((G:ℝ)+2)^6) → Height H u → Height H δ →
      ∃ a : Code (Window.Array S w m g ⊕ Fin (P H)),
        Code.Printable (P H) a ∧ a.length ≤ P H ∧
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

theorem PrintWindow.windowSpec {P : Overhead} (h : PrintWindow P) : WindowSpec P := by
  intro n m g q b Q G H S w t p T z r hβ hS hn hm hg hq hG hm' hSG hH hw hb hQ hn' hg' hr
    u δ hi hd hu ht
  obtain ⟨a,_,ha⟩ := h z r hβ hS hn hm hg hq hG hm' hSG hH hw hb hQ hn' hg' hr u δ hi hd hu ht
  exact ⟨a,ha⟩

end CoulombDynamics.Leaf
