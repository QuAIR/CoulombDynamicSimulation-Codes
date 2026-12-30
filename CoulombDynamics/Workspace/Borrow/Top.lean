module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Workspace.Borrow.PaletteProgram

/-!
# A complete outer step above one uniform child program

The program is composed of explicit gates, including all borrowing,
unborrowing, measurement-free seed preparation and recovery. Here the
child contract still has arbitrary error and arbitrary gate allowance.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Borrow

open Execution Matrix Function.Embedding CoulombDynamics.Partition
open CoulombDynamics.Partition.ColorWord
open CoulombDynamics.Frame (GeneratorTable runTerms)
open scoped Matrix.Norms.L2Operator
set_option synthInstance.maxSize 65536
set_option maxHeartbeats 1800000

variable {n S w m g Q B a k h q : ℕ} {σ : Type} [Fintype σ] [Address σ] [DecidableEq σ]
    {F : GeneratorTable n m g σ} {T u d η : ℝ}

def Packable.data (hf : Packable q T F) (order : σ ≃ Fin (Fintype.card σ))
    (src : σ → Bits (Window.Position w)) (blank : Model.Record m g) : Payload n m g w σ where
  order := order
  src := src
  blank := blank
  G := (consecutive n σ).table F
  smooth := (consecutive n σ).table_smooth hf.dense
  recorded := (consecutive n σ).table_supported hf.dense

abbrev BankWires (D : Seed.BinaryField) (Q B q w m g : ℕ) :=
  FinishPool (motor D Q q B w m g) (D.Coords Q (q+1)) (innerCount Q)

def totalWidth (D : Seed.BinaryField) (Q B q w m g : ℕ) :=
  wireBudget D Q (q+1) (innerCount Q) (outerColors B Q) w
    (Fintype.card (RecordWires m g)) + 2*(2*Q*(q+1)*D.digits+innerCount Q)+7

theorem bank_width (D : Seed.BinaryField) (Q B q w m g : ℕ) :
    Fintype.card (BankWires D Q B q w m g) = totalWidth D Q B q w m g := by
  rw [finish_count,Fintype.card_fin,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  rfl

def price (D : Seed.BinaryField) (Q B q w m g S a n h N : ℕ) :=
  runLength D Q B q (loanLength D Q q B w m g S a n h N)

variable [NeZero S] [NeZero B]
  (hf : Packable q T F) (hu : 0 ≤ u) (hd : u+d ≤ T) (hd' : 0 ≤ d)
  (order : σ ≃ Fin (Fintype.card σ)) (src : σ → Bits (Window.Position w)) (blank : Model.Record m g)
  (D : Seed.BinaryField) (z : Packed n σ → D.carrier) (hQ : 4 ≤ Q) (hB : 64 ≤ B)
  (hm : 1 ≤ m) (hS : S ≤ n/2) (hh : h ≤ n/2) (hs : h+S ≤ n/2)
  (hp : borrowSize D Q q B w m g S a ≤ h)
  (p : Program (Window.Array S w m g ⊕ Fin a))

def top : Program (Wires n (RecordWires m g) (BankWires D Q B q w m g)) :=
  run D hQ hB (((hf.shift hu hd).data order src blank).plan D hB z hm hS hh hs hp p)

theorem top_price (hl : p.length ≤ a) :
    (top hf hu hd order src blank D z hQ hB hm hS hh hs hp p).length ≤
      price D Q B q w m g S a n h (total n σ) :=
  run_length D hQ hB _ (((hf.shift hu hd).data order src blank).plan_length
    D hB z hm hS hh hs hp p hl)

include hd' in
theorem top_clean (hz : Function.Injective z) (hq : Q ≤ B) (ht : 32*d ≤ outerStep B Q)
    (hR : 64*Q*outerColors B Q ≤ total n σ)
    (hw : Seed.requirement (4*total n σ) (outerColors B Q) Q ≤ 2^D.digits)
    (hw' : total n σ < 2^w) (hc : 2*total n σ/B ≤ S) (hc' : total n σ ≤ B*S)
    (hk : 2*k ≤ n) (hl : h+S ≤ k)
    (ha : ((hf.shift hu hd).data order src blank).Runs p Q (q+1) (1/256) (32*d) η) :
    Clean (legal n m g (BankWires D Q B q w m g))
      (Paired (pairs (2*(n/2-k)) (show 2*(n/2-k)+2*k ≤ n by omega)))
      (top hf hu hd order src blank D z hQ hB hm hS hh hs hp p)
      (runTerms F (u+d) * (runTerms F u)ᴴ) (runLoss B Q η) := by
  have hb : outerColors B Q < 2^D.digits := by
    have hpos := (outerColors_bounds hQ hB).1
    have h₁ : 1 ≤ total n σ := (show 1 ≤ 64*Q*outerColors B Q by
      have : 0 < outerColors B Q := by omega
      exact Nat.pos_of_ne_zero (by positivity)).trans hR
    refine lt_of_lt_of_le ?_ hw
    unfold Seed.requirement
    exact (show outerColors B Q < 4*total n σ * outerColors B Q by nlinarith).trans_le
      (Nat.le_mul_of_pos_right _ (by positivity))
  apply (consecutive n σ).run_clean D hz (Packing.consecutive_together _ (by omega))
    hf hu hd hd' hQ hB hq ht hR hw _ ha.pos
  exact ((hf.shift hu hd).data order src blank).plan_clean D hB z hm hS hh hs hp
    hb hw' hQ hR (by norm_num) ((consecutive n σ).table_bounded
      (ξ:=1/256) (hf.shift hu hd).dense (by norm_num) (by norm_num)) ha hc hc' hk hl

end CoulombDynamics.Workspace.Borrow
