module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Workspace.Borrow.Physical
public import CoulombDynamics.Workspace.Borrow.Scale
public import CoulombDynamics.Workspace.Borrow.Quota

/-!
# A paired primitive at one clock offset

The price and workspace polynomials are independent of the number
of particles and wires. A fresh field for the outer control is selected
by its binary size, with contiguous catalog addresses as evaluation points.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Borrow

open Model Matrix Execution CoulombDynamics.Partition CoulombDynamics.FinalTime
open CoulombDynamics.Partition.ColorWord
open CoulombDynamics.Frame (GeneratorTable runTerms)
open scoped Matrix.Norms.L2Operator
set_option synthInstance.maxSize 65536
set_option maxHeartbeats 2000000

variable {n S m g Q q C c k N₀ : ℕ} {σ : Type} [Fintype σ] [Address σ] [DecidableEq σ]
  {F : GeneratorTable n m g σ} {T t δ : ℝ} {B U : Overhead}

def points (Q n : ℕ) (order : σ ≃ Fin (Fintype.card σ)) (hN : 2*total n σ ≤ 2^Q) :
    Packed n σ ↪ (Bounds.binary Q).carrier :=
  have hz : total n σ ≤ 2^(4*Q+1) := (show total n σ ≤ 2^Q by omega).trans
    (Nat.pow_le_pow_right (by decide) (by omega))
  ((catalog n order).key.toEmbedding.trans (Fin.castLEEmb (hz.trans (Seed.chosen_large _)))).trans
    (Bounds.binary Q).index.symm.toEmbedding

theorem deliver (hf : Packable q T F) (ht : 0 ≤ t) (hd : t+δ ≤ T) (hd' : 0 ≤ δ)
    (order : σ ≃ Fin (Fintype.card σ)) (src : σ → Bits (Window.Position (rowBits Q)))
    (blank : Record m g)
    (hn : 1 ≤ n) (hm : 1 ≤ m) (hQ : 128 ≤ Q) (hq : q ≤ Q) (hm' : m ≤ 2^Q)
    (hB : 64 ≤ B Q) (hB' : Q ≤ B Q) (hk : 2*k ≤ n)
    (hs : 2*total n σ/(B Q) ≤ S) (hs' : total n σ ≤ (B Q)*S)
    (hl : S*Bounds.perRow g U Q + S ≤ k) (hw : Bounds.scratch B Q + 1 ≤ S)
    (hR : 64*Q*outerColors (B Q) Q ≤ total n σ)
    (hN : 2*total n σ ≤ 2^Q) (hN' : total n σ ≤ N₀) (h₀ : 1 ≤ N₀) (hC : N₀ ≤ C*n)
    (hδ : 32*δ ≤ outerStep (B Q) Q)
    (p : Program (Window.Array S (rowBits Q) m g ⊕ Fin (S*U Q))) (hp : p.length ≤ S*U Q)
    (ha : ((hf.shift ht hd).data order src blank).Runs p Q (q+1) (1/256) (32*δ)
        (Bounds.tolerance U Q (total n σ))) :
    AtDepth (Paired (donors n k hk)) (runTerms F (t+δ) * (runTerms F t)ᴴ)
      (segmentError (Bounds.allowance B U) Q N₀) (Bounds.space B g Q)
      ((n:ℝ)*Bounds.gates B U g C Q) (n*Bounds.gates B U g C Q) := by
  let _ : NeZero S := ⟨by omega⟩
  let _ : NeZero (B Q) := ⟨by omega⟩
  let h := S*Bounds.perRow g U Q
  have h₁ : h+S ≤ k := hl
  have h₂ : h+S ≤ n/2 := by omega
  have h₃ : S ≤ n/2 := by omega
  have h₄ : h ≤ n/2 := by omega
  have hq' : 4 ≤ Q := by omega
  have hh : borrowSize (Bounds.binary Q) Q q (B Q) (rowBits Q) m g S (S*U Q) ≤ h :=
    Bounds.donor_bits hq' hB hq hm' hw g U
  let z := points Q n order hN
  have he : outerColors (B Q) Q ≤ total n σ :=
    (Nat.le_mul_of_pos_left _ (show 0 < 64*Q by omega)).trans hR
  have hfield := Bounds.binary_size hN he
  have hw' : total n σ < 2^rowBits Q := (show total n σ < 2^Q by
    have : 0 < 2^Q := by positivity
    omega).trans_le (Nat.pow_le_pow_right (by decide) (by change Q ≤ 2*Q+2; omega))
  have hclean := top_clean hf ht hd hd' order src blank (Bounds.binary Q) z hq' hB hm h₃ h₄ h₂
    hh p z.injective hB' hδ hR hfield hw' hs hs' hk hl ha
  have hgate := (top_price hf ht hd order src blank (Bounds.binary Q) z hq' hB hm h₃ h₄ h₂
    hh p hp).trans (Bounds.gates_le hn (by omega) (by omega) (hN'.trans hC)
      hq' hB hq hm' g (Nat.mul_le_mul_right _ (show S ≤ n by omega)))
  have hspace := (bank_width (Bounds.binary Q) Q (B Q) q (rowBits Q) m g).le.trans
    (Bounds.space_le hq' hB hq hm' g)
  have herror := Bounds.loss_le U hq' hB h₀ hN'
  exact AtDepth.of_program _ (hclean.weaken herror) hspace (by exact_mod_cast hgate)
    ((RunsIn.sequential _).weaken hgate)

end CoulombDynamics.Workspace.Borrow
