module

public import CoulombDynamics.Workspace.Borrow.Roster
public import CoulombDynamics.Partition.TreeSpec

/-!
# The child solver contract at a paired node

Only the full-color action is needed from one child. A rejected seed
or a disabled interpolation label invokes the same list on zero wires.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Borrow

open Execution Matrix Function.Embedding CoulombDynamics.Partition
open CoulombDynamics.Partition.ColorWord
open scoped Classical Matrix.Norms.L2Operator
set_option synthInstance.maxSize 32768

variable {n S w m g Q P : ℕ} {σ R : Type} [Fintype σ]

abbrev total (n : ℕ) (σ : Type) [Fintype σ] := Fintype.card (Packed n σ)

def packedIndex (n : ℕ) (order : σ ≃ Fin (Fintype.card σ)) : Packed n σ ↪ Fin (2*total n σ) :=
  (catalog n order).key.toEmbedding.trans (Fin.castLEEmb (by unfold total; omega))

structure Payload (n m g w : ℕ) (σ : Type) [Fintype σ] where
  order : σ ≃ Fin (Fintype.card σ)
  src : σ → Bits (Window.Position w)
  blank : Model.Record m g
  G : Table (Packed n σ) (Model.Config n m g)
  smooth : Smooth G
  recorded : Recorded (fun i => (consecutive n σ).label (.inl i)) G

namespace Payload

variable (D : Payload n m g w σ)

def system : Window.System n m g (total n σ) w σ (Packed n σ) where
  pack := (consecutive n σ).label
  decode := (consecutive n σ).decode
  index := packedIndex n D.order
  src := D.src
  blank := D.blank
  G := D.G
  decode_pack i := ⟨_,((consecutive n σ).decode_iff _ _ (.inl i)).mpr ⟨rfl,rfl⟩⟩
  pack_decode _ _ _ h := (((consecutive n σ).decode_iff _ _ _).mp h).1
  smooth := D.smooth
  recorded := D.recorded

variable [Fintype R] [DecidableEq R]

structure Runs (q : Program (Window.Array S w m g ⊕ R)) (Q P : ℕ) (ξ T η : ℝ) : Prop where
  pos : 0 ≤ η
  idle : Sends q 0 0
  solve : ∀ (p : Window.Span (Packed n σ)) (h : D.system.Valid p Q P ξ T)
      (hS : p.slots (total n σ) ≤ S),
    let d := (D.system.encodeAt p h.fits hS).trans (pad _ R)
    ‖Program.eval q * encode d - encode d * D.system.target p T‖ ≤ η

variable {D} {ξ T η : ℝ} {q : Program (Window.Array S w m g ⊕ R)}
  (hr : D.Runs q Q P ξ T η)

include hr in
theorem Runs.empty {W : ℕ} (e : Fin W ↪ Packed n σ) (hs : W ≤ 0) (hS : 0 ≤ S) (b : ℕ) :
    Loader.Solves D.order D.src q e hs hS b 1 η := by
  refine ⟨1,(replica_one _).symm,?_⟩
  let d := (windowCode D.order D.src e hs hS b m g).trans (pad _ R)
  have he (x) : d x = 0 := by
    funext i
    rcases i with i|i
    · change Window.row (consecutive n σ).label (consecutive n σ).decode e
        (fun v => ((catalog n D.order).key v).val) D.src 1 0 b x i.1.val i.2 = 0
      simp [Window.row]
    rfl
  have hh : Program.eval q * encode d = encode d := by
    ext y x
    have hv := congrArg (fun a => a y) hr.idle
    simpa [Matrix.mul_apply,Matrix.mulVec,dotProduct,ket_apply,he] using hv
  rw [Matrix.mul_one,hh,sub_self,norm_zero]
  exact hr.pos

include hr in
theorem Runs.color (p : Window.Span (Packed n σ)) (h : D.system.Valid p Q P ξ T)
    (hS : p.slots (total n σ) ≤ S)
    (c : Packed n σ → ZMod p.den) (j : ZMod p.den) (he : ∀ v, v ∈ Set.range p.e ↔ c v = j) :
    Loader.Solves D.order D.src q p.e h.fits hS p.den (path (child D.G c j) T) η :=
  ⟨D.system.target p T,color_replica D.system p c j he T,hr.solve p h hS⟩

end Payload
end CoulombDynamics.Workspace.Borrow
