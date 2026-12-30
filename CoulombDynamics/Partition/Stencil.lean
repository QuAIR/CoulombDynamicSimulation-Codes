module

public import CoulombDynamics.Partition.Parcel
public import CoulombDynamics.Partition.Transit

/-!
# Generating child templates on dense parent offsets

The integer division remainder is unused. All other slots, including
the empty tail of a short child, receive a valid header.
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.Window.Split

open Execution ColorWord
open scoped Classical
set_option synthInstance.maxSize 2048

variable {n m g N Q P w S R W : ℕ} {J V σ : Type} [Fintype J] {ξ T : ℝ}
  {A : Layout N S J V} (F : Split A Q R)

abbrev Forms := Σ i : F.Next, Fin ((F.span i).slots N)

def blockSize (j : J) := A.len j / F.fan j

theorem blockSize_pos (hQ : 4 ≤ Q) (j : J) (hr : F.run j) : 0 < F.blockSize j :=
  Nat.div_pos (F.fits hQ j hr) (NeZero.pos _)

theorem fullBlocks (j : J) : F.fan j * F.blockSize j ≤ A.len j := Nat.mul_div_le _ _

def shift (z : F.Forms) := z.1.2.val * F.blockSize z.1.1.val + z.2.val

theorem offset_lt (z : F.Forms) : z.2.val < F.blockSize z.1.1.val :=
  z.2.isLt.trans_eq (F.span_len z.1)

theorem shift_lt (z : F.Forms) : F.shift z < F.fan z.1.1.val * F.blockSize z.1.1.val := by
  refine lt_of_lt_of_le (Nat.add_lt_add_left (F.offset_lt z) _) ?_
  rw [← Nat.succ_mul]
  exact Nat.mul_le_mul_right _ (ZMod.val_lt z.1.2)

def atParent (z : F.Forms) : Fin (A.len z.1.1.val) :=
  ⟨F.shift z,(F.shift_lt z).trans_le (F.fullBlocks _)⟩

def fromForm : F.Forms ↪ Fin S where
  toFun z := A.cells.atRow z.1.1.val (F.atParent z)
  inj' := by
    rintro ⟨⟨⟨j,hj⟩,c⟩,u⟩ ⟨⟨⟨k,hk⟩,d⟩,v⟩ h
    let p : F.Forms := ⟨⟨⟨j,hj⟩,c⟩,u⟩
    have he : (⟨j,F.atParent p⟩ : Σ j, Fin (A.len j)) =
        ⟨k,F.atParent ⟨⟨⟨k,hk⟩,d⟩,v⟩⟩ := A.cells.index.injective h
    have h₁ : j = k := congrArg Sigma.fst he
    subst k
    have hu : u.val < F.blockSize j := F.offset_lt p
    have hv : v.val < F.blockSize j := F.offset_lt ⟨⟨⟨j,hk⟩,d⟩,v⟩
    have hd : c.val * F.blockSize j + u.val = d.val * F.blockSize j + v.val :=
      congrArg (fun z => z.2.val) he
    have h₂ := congrArg (· / F.blockSize j) hd
    have hb : 0 < F.blockSize j := Nat.zero_lt_of_lt hu
    simp only [Nat.mul_comm _ (F.blockSize j),Nat.mul_add_div hb,Nat.div_eq_of_lt hu,
      Nat.div_eq_of_lt hv,Nat.add_zero] at h₂
    have hc := ZMod.val_injective _ h₂
    subst d
    exact congrArg (Sigma.mk _) (Fin.ext (Nat.add_left_cancel hd))

def needed (j : J) (q : Fin (A.len j)) :=
  F.run j ∧ q.val < F.fan j * F.blockSize j

def formCode (j : J) (q : Fin (A.len j)) :=
  if F.needed j q then F.base j + q.val + 1 else 0

def formCodes := A.cells.tabulate 0 F.formCode

def sketch (w : ℕ) (j : J) (q : Fin (A.len j)) :=
  if F.needed j q then
    plain w (q.val % F.blockSize j) (F.blockSize j)
      (Load.count (F.color j) ↑(q.val / F.blockSize j)) ((A.span j).den * F.fan j)
  else 0

def sketches (w : ℕ) := A.cells.tabulate 0 (F.sketch w)

theorem needed_parent (z : F.Forms) : F.needed z.1.1.val (F.atParent z) :=
  ⟨z.1.1.property,F.shift_lt z⟩

theorem formCode_at (hQ : 4 ≤ Q) (z : F.Forms) :
    F.formCodes (F.fromForm z) = ((F.blocks hQ).index z).val + 1 := by
  change F.formCodes (A.cells.atRow z.1.1.val (F.atParent z)) = _
  rw [formCodes,A.cells.tabulate_row,formCode,ite_eq_left (F.needed_parent z)]
  change F.base _ + (z.1.2.val * F.blockSize z.1.1.val + z.2.val) + 1 = _
  rw [← Nat.add_assoc]
  rfl

theorem sketch_at (w : ℕ) (z : F.Forms) :
    F.sketches w (F.fromForm z) = plain w z.2.val ((F.span z.1).slots N) (F.span z.1).count
      (F.span z.1).den := by
  change F.sketches w (A.cells.atRow z.1.1.val (F.atParent z)) = _
  rw [sketches,A.cells.tabulate_row,sketch,ite_eq_left (F.needed_parent z)]
  have hv := F.offset_lt z
  have hb := Nat.zero_lt_of_lt hv
  have hd : (F.atParent z).val / F.blockSize z.1.1.val = z.1.2.val := by
    rw [atParent]; dsimp only
    rw [shift,Nat.mul_comm,Nat.mul_add_div hb,Nat.div_eq_of_lt hv,Nat.add_zero]
  have hm : (F.atParent z).val % F.blockSize z.1.1.val = z.2.val := by
    rw [atParent]; dsimp only
    rw [shift,Nat.mul_comm,Nat.mul_add_mod,Nat.mod_eq_of_lt hv]
  rw [hd,hm,ZMod.natCast_zmod_val]
  exact congrArg (fun t => plain w z.2.val t (F.span z.1).count (F.span z.1).den)
    (F.span_len z.1).symm

end CoulombDynamics.Partition.Window.Split
