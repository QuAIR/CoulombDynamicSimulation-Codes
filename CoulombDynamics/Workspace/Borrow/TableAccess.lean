module

public import CoulombDynamics.Workspace.Borrow.StaticSource

/-!
# Exact table access for the two physical loaders

In the full layout even the first electronic port has a direct address.
In the packed layout source rows start just after the last record pair.
The number of rows comes from the last entry of the in-place prefix
column. This also covers a system with no sources.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Borrow.Lookup.StaticSource

open Model Execution CoulombDynamics.Partition
open CoulombDynamics.Frame (Label ScalarSample)
open CoulombDynamics.Uniform (replicaOrder labelOrder)
open CoulombDynamics.Leaf.Source (src)
open CoulombDynamics.FinalTime (Stage)
open CoulombDynamics.FinalTime.Full
open ReadCursor ReadCursor.Overlay
set_option synthInstance.maxSize 2048

variable {n m g w b q Q : ℕ} {p : Parameters} {T : ℝ} (r : ScalarSample p T b)

theorem count (h : 2*r.records n ≤ 2^Q) :
    Fintype.card r.Replica = column (slots r Q) p.sources + 1 := by
  have hc : Column r.coarse.copies (column (slots r Q)) :=
    (indexed (x:=raw r) (fun _ => rfl) (sizes r h).2.2).1
  rw [hc.eq le_rfl,Uniform.offset_end]
  simp [ScalarSample.Replica,Frame.CoarseCharges.Replica]

def packed (n Q w : ℕ) (y : Overlay.Bank p.sources) (i : ℕ) : Bits (Info w) :=
  if i < (n+1)/2 + (column y p.sources+1) then
    Sum.elim (Sum.elim 0 (Sum.elim 0 (Sum.elim 1
      (fun j => if j.1 = 4 then digits w i j.2 else 0))))
      (fun j => double r n Q w y i j.1 j.2)
  else 0

theorem packed_eq (h : 2*r.records n ≤ 2^Q) (w i : ℕ) :
    original (consecutive n r.Replica) (src r w) (catalog n (replicaOrder r)) i =
      packed r n Q w (slots r Q) i := by
  rw [original_eq (replicaOrder r) n _ (replicaOrder r).apply_symm_apply,row,packed,← count r h]
  have hc : Fintype.card (Packed n r.Replica) = (n+1)/2 + Fintype.card r.Replica :=
    (Fintype.card_sum).trans (by rw [Fintype.card_fin])
  rw [← hc]
  by_cases hi : i < Fintype.card (Packed n r.Replica)
  · rw [dite_eq_left hi,ite_eq_left hi]
    funext j
    rcases j with j|⟨side,j⟩
    · rfl
    exact congrFun (double_eq r h w ⟨i,hi⟩ side).symm j
  rw [dite_eq_right hi,ite_eq_right hi]

theorem full_port (A : Type) (w m g : ℕ) (x : Data n (RecordWires m g)) :
    ports (labelOrder r n).symm A w m g x = .inl
      (⟨x.1.val,by
        have hh := x.1.isLt
        simp only [ScalarSample.records,Frame.recordCount_eq]
        omega⟩, .inr (false,.inr x.2)) := rfl

theorem full_template (h : 2*r.records n ≤ 2^Q) (A : Type) (w : ℕ)
    (z : Stage) (hβ : 0 < r.beta) (hn : 1 ≤ n) (hm : 1 ≤ m) (hg : 1 ≤ g)
    (hq : 1 ≤ q) (t : ℝ) :
    let D := system z r hβ hn hm hg hq t w
    let j := (labelOrder r n).symm
    overwrite (ports j A w m g) 0 (loadAt D j A (fun _ => blank m hg)) =
      FullRows.template A m g (single r n Q w (slots r Q)) := by
  let D := system z r hβ hn hm hg hq t w
  let j := (labelOrder r n).symm
  have hx : ∀ v, D.address v = (j.symm v).val := fun _ => rfl
  refine (FullRows.load D j A hg (single_system z r hβ hn hm hg hq t w) hx).trans ?_
  exact congrArg (FullRows.template A m g) (funext (fun i => (single_eq r h w i).symm))

end CoulombDynamics.Workspace.Borrow.Lookup.StaticSource
