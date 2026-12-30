module

public import CoulombDynamics.Workspace.Borrow.Sampling

/-!
# Combining serial color calls into an outer interval

All colors, including the identity on disabled branches, are evaluated
on one control register. The static gate bound counts all interpolation
labels, colors and three traversals of this list.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Borrow

open Execution Matrix
open CoulombDynamics.Model (Config Op)
open CoulombDynamics.Frame (Label GeneratorTable runTerms)
open CoulombDynamics.Partition
open CoulombDynamics.Partition.ColorWord
open scoped Matrix.Norms.L2Operator
set_option synthInstance.maxSize 65536
set_option maxHeartbeats 1000000

variable {n k m g Q B q : ℕ} {A σ V : Type}
  [Fintype A] [DecidableEq A] [NeZero B]

abbrev Plan (D : Seed.BinaryField) (Q B q n m g : ℕ) (A : Type) :=
  (i : Fin (innerCount Q)) → ZMod (colorNode B 64 i.val) →
    SeedProgram n m g A (D.Coords Q (q+1)) (innerCount Q)

def run (D : Seed.BinaryField) (hQ : 4 ≤ Q) (hB : 64 ≤ B) (f : Plan D Q B q n m g A) :=
  amplify (B:=B) (by omega) (by have := innerCount_bounds hQ; omega)
    (paletteCode (b:=fun i : Fin (innerCount Q) => colorNode B 64 i.val) f)

def runLength (D : Seed.BinaryField) (Q B q L : ℕ) :=
  3*(innerCount Q * (outerColors B Q * L)) + 26*(2*Q*(q+1)*D.digits) +
    101*innerCount Q + 161

omit [Fintype A] in
theorem run_length (D : Seed.BinaryField) (hQ : 4 ≤ Q) (hB : 64 ≤ B) {L : ℕ}
    (f : Plan D Q B q n m g A) (hf : ∀ i j, (f i j).length ≤ L) :
    (run D hQ hB f).length ≤ runLength D Q B q L := by
  have hh := palette_length (b:=fun i : Fin (innerCount Q) => colorNode B 64 i.val)
    (M:=outerColors B Q) f (fun i => peak_le (by omega) (by decide) i) hf
  apply (amplify_length _ _ _).trans
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  unfold runLength
  omega

def runLoss (B Q : ℕ) (η : ℝ) :=
  outerLoss B Q (innerCount Q * ((outerColors B Q : ℝ)*η))

namespace Packing

variable [Fintype σ] [Fintype V] [DecidableEq V] (P : Packing (Label n σ) V)
  {p : Fin k × Bool ↪ Fin n} {F : GeneratorTable n m g σ} {a d T η : ℝ}

theorem run_clean (D : Seed.BinaryField) {z : V → D.carrier} (hz : Function.Injective z)
    (hp : P.Together p) (h : Packable q T F) (ha : 0 ≤ a) (hd : a+d ≤ T) (hd' : 0 ≤ d)
    (hQ : 4 ≤ Q) (hB : 64 ≤ B) (hq : Q ≤ B)
    (ht : 32*d ≤ outerStep B Q) (hR : 64 * Q * outerColors B Q ≤ Fintype.card V)
    (hw : Seed.requirement (4 * Fintype.card V) (outerColors B Q) Q ≤ 2^D.digits)
    (f : Plan D Q B q n m g A) (hη : 0 ≤ η)
    (hf : ∀ i j, Clean (seeded A (recordCode m g) (tagCode (D.Coords Q (q+1)) (innerCount Q))
        (fun _ => Equiv.refl (Fin n))) (SeedPaired p) (f i j)
      (blockDiagonal (oneColor D Q (q+1) z i (32*d) (P.table (offset F a)) j)) η) :
    Clean (legal n m g (FinishPool A (D.Coords Q (q+1)) (innerCount Q))) (Paired p)
      (run D hQ hB f) (runTerms F (a+d) * (runTerms F a)ᴴ) (runLoss B Q η) := by
  have hs := (h.shift ha hd)
  have hg := P.table_smooth hs.dense
  apply P.amplify_clean D hz hp h ha hd hd' hQ hB hq ht hR hw _ _ (by positivity)
  refine palette_clean f
    (fun i j => oneColor D Q (q+1) z i (32*d) (P.table (offset F a)) j)
    _ (fun i => peak_le (by omega) (by decide) i) hη ?_ ?_
  · intro i j
    exact ⟨oneColor_unitary D Q (q+1) z i hg j,
      P.oneColor_respects D Q (q+1) z i hp hs _ j,hf i j⟩
  intro i
  exact oneColor_product D Q (q+1) B z i hg (P.table_commute hs.dense)

end Packing
end CoulombDynamics.Workspace.Borrow
