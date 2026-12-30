module

public import CoulombDynamics.Partition.CacheRequest

/-!
# Correct generation of all cache cells

The same program is used at every level and in both branches. This
includes cells outside the set of widths reached by a valid recursion.
-/

@[expose] public section

namespace CoulombDynamics.Partition.WidthCache.Generator

open Schedule CoulombDynamics.Uniform.Machine
set_option maxHeartbeats 800000

variable {D H : ℕ} (Q S w : ℕ) (j : Index D)

def flag (Q w x : ℕ) : ℕ := if w = 0 ∧ x < Q^3 then 1 else 0

theorem skip_eq (x : Reg → ℕ) (a : Term) :
    (skip a).eval x = flag (x 0) (x 3) (a.eval x) := by
  change (if x 3 = 0 then if a.eval x < x 0 * x 0 * x 0 then 1 else 0 else 0) = _
  rw [flag,pow_succ,pow_two]
  split_ifs <;> simp_all

def left (Q S w : ℕ) (c : Cell D) : Index D :=
  number D (location Q S D (count w c.1.val) c.2.1.val (nextF Q w (WidthCache.width Q S c)))

def right (Q S w : ℕ) (c : Cell D) : Index D :=
  number D (location Q S D c.1.val (count w c.2.1.val) (nextI Q w (WidthCache.width Q S c)))

theorem left_eq (hd : D ≤ H) :
    step (program H) (input Q S D w j.val) 2 = (left Q S w ((number D).symm j)).val := by
  have hf := ((number D).symm j).1.isLt
  have hi := ((number D).symm j).2.1.isLt
  change (locate H (bump forward) inverse (narrower (live H))).eval (input Q S D w j.val) = _
  rw [locate_eq (Q:=Q) (S:=S) (D:=D) rfl rfl rfl, bump_eq,narrower_eq,forward_eq,
    inverse_eq,live_eq hd]
  · rfl
  · rw [bump_eq,forward_eq]
    exact (count_le ..).trans (by omega)
  rw [inverse_eq]
  omega

theorem right_eq (hd : D ≤ H) :
    step (program H) (input Q S D w j.val) 3 = (right Q S w ((number D).symm j)).val := by
  have hf := ((number D).symm j).1.isLt
  have hi := ((number D).symm j).2.1.isLt
  change (locate H forward (bump inverse) (thin (live H))).eval (input Q S D w j.val) = _
  rw [locate_eq (Q:=Q) (S:=S) (D:=D) rfl rfl rfl,bump_eq,thin_eq,forward_eq,
    inverse_eq,live_eq hd]
  · rfl
  · rw [forward_eq]
    omega
  rw [bump_eq,inverse_eq]
  exact (count_le ..).trans (by omega)

theorem decode_request (c : Cell D) (y : Reg → ℕ)
    (h₀ : y 0 = flag Q w (WidthCache.width Q S c))
    (h₁ : y 1 = WidthCache.width Q S c) (h₂ : y 2 = (left Q S w c).val)
    (h₃ : y 3 = (right Q S w c).val) (h₄ : y 4 = w) :
    decode D y = request Q S w c := by
  have hl := (left Q S w c).isLt
  have hr := (right Q S w c).isLt
  rw [decode,request]
  dsimp only
  split
  · rename_i h
    have hf : ¬(w = 0 ∧ WidthCache.width Q S c < Q^3) := by
      intro he
      rw [flag,ite_eq_left he] at h₀
      omega
    rw [ite_eq_right hf,h₄,h₁]
    exact congrArg₂ (Request.add w (WidthCache.width Q S c)) (Fin.ext h₂) (Fin.ext h₃)
  rename_i h
  rw [ite_eq_left]
  by_contra he
  rw [flag,ite_eq_right he] at h₀
  exact h ⟨h₀,h₂.trans_lt hl,h₃.trans_lt hr⟩

theorem request_eq (hd : D ≤ H) :
    decode D (step (program H) (input Q S D w j.val)) =
      request Q S w ((number D).symm j) := by
  refine decode_request Q S w _ _ ?_ (live_eq hd Q S w j)
    (left_eq Q S w j hd) (right_eq Q S w j hd) rfl
  change (skip (live H)).eval (input Q S D w j.val) = _
  rw [skip_eq,live_eq hd]
  rfl

end CoulombDynamics.Partition.WidthCache.Generator
