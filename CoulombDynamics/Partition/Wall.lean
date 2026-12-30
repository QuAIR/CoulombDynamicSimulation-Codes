module

public import CoulombDynamics.Partition.Coin

/-!
# A unary register with a moving boundary

A word beginning with k ones and ending in zeros represents k. At step k
a pulse on wire k is enabled by wire k-1. Earlier branches stay untouched,
and the last branch is split in two by this single physical gate.
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.Wall

open Matrix Execution Function

variable {W : Type} [Fintype W] [DecidableEq W] {n : ℕ}

theorem branch (p : Probability) (t : W) (x : Bits W) (h : x t = 0) :
    (unary t p.pulse).eval *ᵥ ket x =
      p.first • ket x + p.second • ket (update x t 1) := by
  funext y
  have hz : line t y (ket x) 1 = 0 := by
    have hn : update y t 1 ≠ x := fun he => by
      have h' := congrFun he t
      rw [update_self, h] at h'
      contradiction
    simp [line, ket_apply, hn]
  rw [unary_mulVec, p.pulse_apply _ hz]
  by_cases h0 : y t = 0
  · have hn : y ≠ update x t 1 := fun he => by
      have h' := congrFun he t
      rw [update_self, h0] at h'
      contradiction
    have he : update y t 0 = y := by rw [← h0, update_eq_self]
    simp [h0, line, he, ket_apply, hn]
  · have hb (i : Bit) : i = 0 ∨ i = 1 := by fin_cases i <;> decide
    have h1 : y t = 1 := (hb (y t)).resolve_left h0
    have hn : y ≠ x := fun he => h0 (he ▸ h)
    have he : update y t 0 = x ↔ y = update x t 1 := by
      constructor
      · intro he
        rw [← he, update_idem, ← h1, update_eq_self]
      · intro he
        rw [he, update_idem, ← h, update_eq_self]
    simp [h0, line, ket_apply, hn, he]

theorem conditional (t c : W) (h : t ≠ c) (a : Pulse) (x : Bits W) :
    (binary t c h 1 a).eval *ᵥ ket x =
      if x c = 1 then (unary t a).eval *ᵥ ket x else ket x := by
  funext y
  rw [binary_mulVec]
  by_cases he : y c = x c
  · by_cases hc : x c = 1
    · rw [ite_eq_left hc, unary_mulVec, he, whenBit, ite_eq_left hc]
    · rw [ite_eq_right hc, he, whenBit, ite_eq_right hc, one_mulVec, line, update_eq_self]
  · have hn : y ≠ x := fun hxy => he (hxy ▸ rfl)
    have hz : line t y (ket x) = 0 := by
      funext i
      have hn' : update y t i ≠ x := fun h' => he (by
        simpa [h.symm] using congrFun h' c)
      simp [line, ket_apply, hn']
    split
    · rw [unary_mulVec, hz, mulVec_zero, mulVec_zero]
    · simp [hz, ket_apply, hn]

def word (n k : ℕ) : Bits (Fin n) := fun i => if i.val < k then 1 else 0

theorem word_zero (n : ℕ) : word n 0 = 0 := by funext i; simp [word]

theorem word_succ (m : Fin n) : update (word n m.val) m 1 = word n (m.val + 1) := by
  funext i
  by_cases hi : i = m
  · subst i
    simp [word]
  · rw [update_of_ne hi]
    have hil : i.val < m.val + 1 ↔ i.val < m.val := by omega
    simp [word, hil]

def encode (n : ℕ) : Fin (n+1) ↪ Bits (Fin n) where
  toFun k := word n k.val
  inj' := by
    intro a b h
    apply Fin.ext
    by_contra he
    rcases lt_or_gt_of_ne he with hab | hba
    · have hx := congrFun h (⟨a.val, by omega⟩ : Fin n)
      simp [word, hab] at hx
    · have hx := congrFun h (⟨b.val, by omega⟩ : Fin n)
      simp [word, hba] at hx

def step (m : Fin n) (p : Probability) : Instruction (Fin n) :=
  if h : m.val = 0 then .one m p.pulse
  else .two m ⟨m.val - 1, by omega⟩ (by intro he; have := congrArg Fin.val he; simp at this; omega)
    1 p.pulse

theorem step_past (m : Fin n) (p : Probability) {k : ℕ} (hk : k < m.val) :
    (step m p).gate.eval *ᵥ ket (word n k) = ket (word n k) := by
  rw [step, dite_eq_right (by omega), Instruction.gate, conditional]
  simp [word, show ¬m.val - 1 < k by omega]

theorem step_live (m : Fin n) (p : Probability) :
    (step m p).gate.eval *ᵥ ket (word n m.val) =
      p.first • ket (word n m.val) + p.second • ket (word n (m.val + 1)) := by
  have hx : word n m.val m = 0 := by simp [word]
  have he := branch p m _ hx
  rw [word_succ] at he
  rw [step]
  split
  · exact he
  · rw [Instruction.gate, conditional, ite_eq_left]
    · exact he
    · simp [word, show m.val - 1 < m.val by omega]

end CoulombDynamics.Partition.Wall
