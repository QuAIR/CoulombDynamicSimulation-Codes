module

public import CoulombDynamics.Workspace.Borrow.Loader

/-!
# The coherent child call on the borrowed registers

The same child program covers every accepted interval and the empty
window. Orthogonality of the unmodified control words gives one copy
of the error bound for the entire direct sum.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Borrow

open Execution Matrix Function.Embedding CoulombDynamics.Partition
open scoped Classical Matrix.Norms.L2Operator
set_option synthInstance.maxSize 65536
set_option maxHeartbeats 1400000

variable {n W S w m g t l slots B : ℕ} {σ X β R : Type} [Fintype σ]

def windowCode (order : σ ≃ Fin (Fintype.card σ)) (src : σ → Bits (Window.Position w))
    (e : Fin W ↪ Packed n σ) (hfit : W ≤ slots) (hS : slots ≤ S) (den m g : ℕ) :
    (Active e → Model.Record m g) ↪ Bits (Window.Array S w m g) :=
  Window.embedding (consecutive n σ).label (consecutive n σ).decode e
    (fun v => ((catalog n order).key v).val) src 1 hfit hS den m g
    (fun _i => ⟨_,((consecutive n σ).decode_iff _ _ _).mpr ⟨rfl,rfl⟩⟩)

namespace Loader

variable [Fintype X] [DecidableEq X] [NeZero S]
    (order : σ ≃ Fin (Fintype.card σ)) (src : σ → Bits (Window.Position w))
    (s : Packed n σ → Routing.Guard X t) (f : Guide S w → Routing.Guard X l)
    (ht : 1 ≤ t) (B : ℕ)

def invoke (q : Program (Window.Array S w m g ⊕ R)) : Program (Wires n S w m g t l X R) :=
  sandwich (Code.compile (circuit order src s f ht B m g R)) (Program.onWires worker q)

theorem invoke_length (q : Program (Window.Array S w m g ⊕ R)) :
    (invoke order src s f ht B q).length ≤
      2*cost S B t l w (Fintype.card (RecordWires m g)) + q.length := by
  rw [invoke,sandwich_length,Code.length_compile,Program.length_onWires]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (length ..)) _

variable {B} [Fintype β] [DecidableEq β] [Fintype R] [DecidableEq R] {η : ℝ}

def Solves (q : Program (Window.Array S w m g ⊕ R)) {W slots : ℕ}
    (e : Fin W ↪ Packed n σ) (hfit : W ≤ slots) (hS : slots ≤ S)
    (den : ℕ) (U : Model.Op n m g) (η : ℝ) : Prop :=
  let d := (windowCode order src e hfit hS den m g).trans (pad _ R)
  ∃ L, U = replica (subtype (fun i : Fin n => (consecutive n σ).label (.inl i) ∈ Set.range e)) L ∧
    ‖Program.eval q * encode d - encode d * L‖ ≤ η

theorem clean (r : β ↪ Bits X) (den : ℕ) (τ : β → ℕ)
    (hs : ∀ z, ((catalog n order).addresses s (r z)).length ≤ τ z)
    (hS : ∀ z, τ z ≤ S)
    (hB : Fintype.card (Packed n σ) ≤ B*S)
    (hw : Fintype.card (Packed n σ) < 2^w) (hu : S ≤ n/2)
    (hf : ∀ z i, (f i).bit (r z) =
      descriptors w i.1.val (τ z) ((catalog n order).addresses s (r z)).length den i.2)
    (π : β → Equiv.Perm (Fin (n/2)))
    (ha : ∀ z, Aligned ((catalog n order).entry s (r z)) (π z))
    {q : Program (Window.Array S w m g ⊕ R)} {U : β → Model.Op n m g} (hη : 0 ≤ η)
    (hq : ∀ z, Solves order src q ((catalog n order).entry s (r z)) (hs z) (hS z) den (U z) η) :
    let e := (visible (FrontRows n S) (recordCode m g) r).trans (pad _ (Store S w m g t l R))
    ∃ F, (∀ z, Localizes (permFront hu (π z)) (F z) (U z)) ∧
      ‖Program.eval (invoke order src s f ht B q) * encode e -
        encode e * blockDiagonal F‖ ≤ η := by
  let a := catalog n order
  let E z := a.entry s (r z)
  let pick z := (ha z).take ((hs z).trans (hS z)) hu
  let d z := windowCode order src (E z) (hs z) (hS z) den m g
  unfold Solves at hq
  choose L hL hq using hq
  refine ⟨fun z => replica (pick z) (L z),?_,?_⟩
  · intro z
    rw [hL z,← (ha z).take_trans ((hs z).trans (hS z)) hu]
    exact localizes_replica _ _ _
  refine (residence_loaded (recordCode m g) r pick d R (Pool t l w)).clean
    viewer_apart ?_ hη hq
  rintro ⟨x,z⟩
  rw [waiting_initial]
  exact moves order src s f ht R (r z) (hs z) (hS z) hB hw hu (hf z) (ha z) x

end Loader
end CoulombDynamics.Workspace.Borrow
