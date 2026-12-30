module

public import CoulombDynamics.Workspace.Borrow.FullRows

/-!
# Metadata generated from the original source data

The evaluator reads a source index from the offset search and uses
the adjacent difference for its denominator. Both the single-record
and paired-record templates use the same evaluator. No replica list
is stored, and proportional copy counts need no repeated scans.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Borrow.Lookup.StaticSource

open Model Execution CoulombDynamics.Partition
open CoulombDynamics.Frame (Label ScalarSample)
open CoulombDynamics.Uniform (replicaOrder labelOrder)
open CoulombDynamics.Leaf.Source (src)
open ReadCursor ReadCursor.Overlay

variable {n m g w b Q : ℕ} {p : Parameters} {T : ℝ} (r : ScalarSample p T b)

def fields (w : ℕ) (num den : ℕ) (pos : Fin 3 → ℤ) : Bits (Window.Position w) :=
  Sum.elim (fun _ => 1) (Sum.elim (fun _ => 1) (Sum.elim 0
    (Sum.elim (digits w num) (Sum.elim (digits w den)
      (fun j => signedDigits w (pos j.1) j.2)))))

def fromIndex (Q w : ℕ) (y : Overlay.Bank p.sources) : Option (ℕ × ℕ) → Bits (Window.Position w)
  | none => fields w 0 1 0
  | some (i,_) =>
    if hi : i < p.sources then
      let a : Fin p.sources := ⟨i,hi⟩
      fields w ((r.charge a).code-1).toNat (2^b*(lookup Q y a+1))
        (fun j => (r.position a j).code)
    else 0

def sourceAt (Q w : ℕ) (y : Overlay.Bank p.sources) (i : ℕ) :=
  fromIndex r Q w y (output p.sources Q (column y) i)

theorem decode_index (h : 2*r.records n ≤ 2^Q) (w : ℕ) (i : r.Replica) :
    fromIndex r Q w (slots r Q) (indices r i) = src r w i := by
  rcases i with _|⟨a,k⟩
  · rfl
  rw [indices,fromIndex,dite_eq_left a.isLt]
  dsimp only
  rw [← count_eq r h]
  rfl

theorem sourceAt_eq (h : 2*r.records n ≤ 2^Q) (w : ℕ) (i : Fin (Fintype.card r.Replica)) :
    sourceAt r Q w (slots r Q) i.val = src r w ((replicaOrder r).symm i) := by
  obtain ⟨hs,hN,hd⟩ := sizes r h
  have hc : Column r.coarse.copies (column (slots r Q)) :=
    (indexed (x:=raw r) (fun _ => rfl) hd).1
  rw [sourceAt,hc.coord hd hs (i.isLt.le.trans hN),inverse r hs,decode_index r h]

def single (n Q w : ℕ) (y : Overlay.Bank p.sources) (i : Fin (r.records n)) : Bits (Window.Position w) :=
  if i.val < n then Window.electron w i.val else sourceAt r Q w y (i.val-n)

theorem single_eq (h : 2*r.records n ≤ 2^Q) (w : ℕ) (i : Fin (r.records n)) :
    single r n Q w (slots r Q) i =
      Window.metadata (src r w) (some ((labelOrder r n).symm i)) := by
  obtain ⟨v,rfl⟩ := (labelOrder r n).surjective i
  rw [Equiv.symm_apply_apply,single]
  rcases v with a|a
  · rw [Uniform.labelOrder_electron,ite_eq_left a.isLt]; rfl
  rw [Uniform.labelOrder_source,ite_eq_right (by omega),Nat.add_sub_cancel_left,sourceAt_eq r h,
    Equiv.symm_apply_apply]
  rfl

def double (n Q w : ℕ) (y : Overlay.Bank p.sources) (i : ℕ) (side : Bool) : Bits (Window.Position w) :=
  if i < (n+1)/2 then
    if 2*i+side.toNat < n then Window.electron w (2*i+side.toNat) else 0
  else if side then 0 else sourceAt r Q w y (i-(n+1)/2)

theorem double_eq (h : 2*r.records n ≤ 2^Q) (w : ℕ) (i : Fin (Fintype.card (Packed n r.Replica)))
    (side : Bool) :
    double r n Q w (slots r Q) i.val side =
      Window.metadata (src r w) (decode n (fetch n (replicaOrder r).symm i) side) := by
  rw [double,fetch]
  by_cases hi : i.val < (n+1)/2
  · rw [ite_eq_left hi,dite_eq_left hi,decode]
    split <;> simp [*,Window.metadata]
  rw [ite_eq_right hi,dite_eq_right hi,decode]
  cases side
  · let j : Fin (Fintype.card r.Replica) := ⟨i.val-(n+1)/2,by
      have hh := i.isLt
      simp only [Packed,Label,Fintype.card_sum,Fintype.card_fin] at hh
      omega⟩
    exact sourceAt_eq r h w j
  rfl

end CoulombDynamics.Workspace.Borrow.Lookup.StaticSource
