module

public import CoulombDynamics.Leaf.Roster

/-!
# Padded selection of an entire active table

The draw register has a fixed shape for all smaller groups. Its
accepted prefix consists of complete copies of the current alphabet,
including the rejected unsorted words. A single padding loss therefore
suffices for all variable-width active subsets.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Frame

variable {ι α V : Type*} {W w q N f : ℕ} {A : ℝ}

def drawSize (w q : ℕ) := (binarySize (w+1))^(q+1)

abbrev Draw (w q : ℕ) := Fin (drawSize w q)

instance drawSize_neZero (w q : ℕ) : NeZero (drawSize w q) := by
  unfold drawSize
  infer_instance

theorem drawSize_ge {v : ℕ} (hW : W ≤ w) (hv : v ≤ q+1) : W^v ≤ drawSize w q := by
  apply le_trans (Nat.pow_le_pow_left
    ((Nat.le_succ_of_le hW).trans (binarySize_ge _)) _)
  exact Nat.pow_le_pow_right (NeZero.pos _) hv

def levelCost (w : ℕ) (A : ℝ) := 2 * ((w:ℝ)+1) * A

def groupCost (w q : ℕ) (A : ℝ) := 2 * ((q:ℝ)+1) * levelCost w A

theorem levelCost_pos (hA : 0 < A) (w : ℕ) : 0 < levelCost w A := by
  unfold levelCost
  positivity

theorem groupCost_pos (hA : 0 < A) (w q : ℕ) : 0 < groupCost w q A := by
  unfold groupCost levelCost
  positivity

theorem level_le (hN : 1 ≤ N) (hW : f * W ≤ 8*N) (hw : W ≤ w) (hA : 0 < A) (j : ℕ) :
    2 * (((W^(j+1) : ℕ) : ℝ) * ((f:ℝ)^j * (A * supportCost N (j+1)))) ≤
      levelCost w A := by
  have hw' : (W:ℝ) ≤ w := by exact_mod_cast hw
  rw [Nat.cast_pow]
  calc
    _ = 2 * ((W : ℝ)^(j+1) * ((f:ℝ)^j * supportCost N (j+1))) * A := by ring
    _ ≤ _ := by
      unfold levelCost
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ((level_scale hN hW j).trans (by linarith))
          (by norm_num)) hA.le

def rosterOrder (e : Fin W ↪ V) (s : Finset (Fin W)) :
    Fin (s.map e).card ≃ ↥(s.map e) :=
  (s.orderIsoOfFin (show s.card = (s.map e).card by simp)).toEquiv.trans (s.equivMap e)

variable [DecidableEq ι] [Fintype α] [DecidableEq α] [Nonempty α]
  {B : Finset V → Matrix ι ι ℂ}
  (e : Fin W ↪ V) (P : ∀ s : Finset (Fin W), s.card ≤ q+1 →
    Scaled ι α (A * supportCost N s.card) (B (s.map e)))
  (hN : 1 ≤ N) (hA : 0 < A) (hW : f * W ≤ 8*N) (hw : W ≤ w)

def drawLevel (j : ℕ) (hj : j < q+1) :
    Scaled ι (Draw w q × α) (levelCost w A) (level e f B j) := by
  classical
  by_cases hz : W = 0
  · subst W
    exact (Scaled.zero _ _ _).cast rfl (level_zero _ _ _ _).symm
  letI : NeZero W := ⟨hz⟩
  let Z (u : Fin (j+1) → Fin W) :=
    if StrictMono u then (f:ℝ)^j • B ((entries u).map e) else 0
  let K (u : Fin (j+1) → Fin W) :
      Scaled ι α ((f:ℝ)^j * (A * supportCost N (j+1))) (Z u) := by
    unfold Z
    split
    next hu =>
      have he := entries_card hu
      exact ((P _ (by rw [he]; omega)).factor ((f:ℝ)^j)).cast (by rw [he]) rfl
    · exact Scaled.zero _ _ _
  let R := Scaled.binarySelect (Z := Z) K finFunctionFinEquiv (by positivity)
    (drawSize_ge hw hj)
  have hs := supportCost_pos hN (j+1)
  refine (R.relax (by positivity) (level_le hN hW hw hA j) (levelCost_pos hA _)).cast rfl ?_
  exact entries_sum _ (fun s => (f:ℝ)^j • B (s.map e))

abbrev GroupPaths (w q : ℕ) (α : Type*) := Choice q × Draw w q × α

def groupBlock (h : ∀ s, B s ≠ 0 → 1 ≤ s.card ∧ s.card ≤ q+1) :
    Scaled ι (GroupPaths w q α) (groupCost w q A) (activeSum e f B) := by
  classical
  let R := Scaled.degree (F := level e f B) (Nat.succ_pos q) (drawLevel e P hN hA hW hw)
  exact R.cast (by rw [groupCost, Nat.cast_succ]) (levels_eq e f h)

end CoulombDynamics.Leaf
