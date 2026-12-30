module

public import CoulombDynamics.Uniform.Stream.Navigation

/-!
# Width, time and frame invariants for nested dispatch
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Uniform.Navigation

open Machine CoulombDynamics.Uniform.Stream CoulombDynamics.Uniform.Stream.Cursor

variable {α : Type} {B w d x : ℕ} {p : List α}

structure Safe (B d : ℕ) (r : Result α) (e : Dispatch α) : Prop where
  correct : r.event = e
  count : r.ticks ≤ e.nodes + e.probes
  stack : r.frames ≤ d+1
  limit : e.bank < B^(d+2)

theorem power (hB : 2 ≤ B) (d : ℕ) : B < B^(d+2) := by
  have h : B^1 < B^(d+2) := Nat.pow_lt_pow_right hB (by omega)
  simpa only [pow_one] using h

theorem width_le (hB : 2 ≤ B) (hw : B^(d+2) ≤ 2^w) : B ≤ 2^w :=
  (power hB d).le.trans hw

theorem index_bound (hB : 2 ≤ B) (x : ℕ) : x%B-1+2 ≤ B := by
  have := Nat.mod_lt x (show 0 < B by omega)
  omega

theorem stopped (hB : 2 ≤ B) : Safe B d (halt (α:=α)) close :=
  ⟨rfl,le_rfl,Nat.succ_le_succ (Nat.zero_le _),Nat.pow_pos (by omega)⟩

theorem burst_safe (hB : 2 ≤ B) (hw : B^(d+2) ≤ 2^w) (hx : x ≤ 2^w) (p : List α) :
    Safe B d (inspect p (bank w B x 0)) (burst p (x%B-1)) := by
  obtain ⟨hi,_,ha,_,_⟩ := outputs (width_le hB hw) hx (Nat.zero_le _)
  refine ⟨?_,le_rfl,Nat.succ_le_succ (Nat.zero_le _),?_⟩
  · simp only [inspect,hi,ha,burst]
  · have := index_bound hB x
    have := power hB d
    simp only [burst]
    split <;> omega

theorem nested_safe (hB : 2 ≤ B) (hw : B^(d+1+2) ≤ 2^w) (hx : x ≤ 2^w)
    (f : ℕ → Result α) (g : ℕ → Dispatch α)
    (h : x/B ≠ 0 → Safe B d (f (x/B)) (g (x/B))) :
    Safe B (d+1) (nested w B x (bank w B x 0) f)
      (descend B (x%B-1) (x/B) (fun _ => g (x/B))) := by
  have hb := width_le hB hw
  obtain ⟨_,ht,_,he,_⟩ := outputs hb hx (Nat.zero_le _)
  have hi := index_bound hB x
  rw [nested,ht,descend]
  split
  · refine ⟨by rw [he],le_rfl,by simp,?_⟩
    have h₁ : B^2 ≤ B^(d+1+2) := Nat.pow_le_pow_right (by omega) (by omega)
    change x%B-1+1+B < _
    nlinarith
  rename_i hn
  specialize h hn
  have hv := Nat.pow_le_pow_right (show 0 < B by omega)
    (show d+2 ≤ d+1+2 by omega)
  have hr := (outputs hb hx (h.limit.le.trans (hv.trans hw))).2.2.2.2
  refine ⟨?_,?_,?_,?_⟩
  · simp only [h.correct,hr,back]
  · change (f (x/B)).ticks+2 ≤ (g (x/B)).nodes+1+((g (x/B)).probes+1)
    have := h.count
    omega
  · exact Nat.succ_le_succ h.stack
  · simp only [back]
    split
    · exact lt_of_le_of_lt hi (power hB _)
    have hl := Nat.mul_le_mul_left B h.limit
    rw [show d+1+2 = (d+2)+1 by omega,pow_succ']
    rw [Nat.mul_succ] at hl
    omega

end CoulombDynamics.Uniform.Navigation
