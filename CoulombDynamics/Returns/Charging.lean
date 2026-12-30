module

public import CoulombDynamics.Returns.Timeline
import Mathlib.Tactic.Linarith

/-!
# Adding the costs of disjoint blocks

The pending word starts at the last completed block. The next segment
closes the block exactly when its elapsed time reaches the detection scale.
The resulting recurrence counts each gate at most once.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Returns

open Execution

variable {W : Type} {n K : ℕ} {d L t h : ℝ} {F : ℝ → Program W → Prop}
    {p : Program W} {l : Timeline W}

def Floor (F : ℝ → Program W → Prop) (n : ℕ) (d L : ℝ) : Prop :=
  ∀ (t h : ℝ) (p q : Program W), d ≤ h → h ≤ L → F t p → F (t+h) (p++q) →
    n ≤ 4*q.length

theorem Floor.segment (hf : Floor F n d L) (hl : l.Along F t p)
    (u v w : Timeline W) (eq : l = u ++ v ++ w)
    (hd : d ≤ v.elapsed) (hL : v.elapsed ≤ L) : n ≤ 4*v.word.length := by
  obtain ⟨hs,ht⟩ := hl.interval u v w eq
  exact hf _ _ _ _ hd hL hs ht

theorem Floor.per_segment (hf : Floor F n d L) (hl : l.Along F t p)
    (hg : ∀ x ∈ l.gaps, d ≤ x ∧ x ≤ L) : ∀ z ∈ l, n ≤ 4*z.gates.length := by
  induction l generalizing t p with
  | nil => simp
  | cons z l ih =>
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · obtain ⟨h₁,h₂⟩ := hg a.gap List.mem_cons_self
      exact hf _ _ _ _ h₁ h₂ hl.start hl.tail.start
    · exact ih hl.tail (fun x hx => hg _ (List.mem_cons_of_mem _ hx)) a ha

theorem cost_sum (hs : ∀ z ∈ l, n ≤ 4*z.gates.length) : n*l.length ≤ 4*l.word.length := by
  induction l with
  | nil => simp
  | cons z l ih =>
    have ht := ih (fun a ha => hs a (List.mem_cons_of_mem _ ha))
    have hh := hs z List.mem_cons_self
    rw [List.length_cons, Nat.mul_succ, Timeline.word_cons, List.length_append]
    omega

theorem Floor.uniform (hf : Floor F n d L) (hl : l.Along F t p)
    (hg : l.gaps = List.replicate K h) (hd : d ≤ h) (hL : h ≤ L) :
    (∀ z ∈ l, n ≤ 4*z.gates.length) ∧ n*K ≤ 4*l.word.length := by
  have hk : l.length = K := by simpa using congrArg List.length hg
  have hs := hf.per_segment hl (by
    intro x hx
    rw [hg] at hx
    rw [List.eq_of_mem_replicate hx]
    exact ⟨hd,hL⟩)
  exact ⟨hs,hk ▸ cost_sum hs⟩

def effective (d : ℝ) (gaps : List ℝ) : ℝ :=
  (gaps.map fun h => min 1 (h/d)).sum

@[simp] theorem effective_nil (d : ℝ) : effective d [] = 0 := rfl

@[simp] theorem effective_cons (d h : ℝ) (l : List ℝ) :
    effective d (h :: l) = min 1 (h/d) + effective d l := rfl

@[simp] theorem effective_append (d : ℝ) (l k : List ℝ) :
    effective d (l ++ k) = effective d l + effective d k := by simp [effective]

theorem Floor.pending (hf : Floor F n d L) (hd : 0 < d) (hL : d ≤ L/2)
    {δ : ℝ} (hδ : 0 ≤ δ) (hshort : δ < d) (hstart : F t p)
    (pending : Program W) (hl : l.Along F (t+δ) (p++pending))
    (hg : ∀ x ∈ l.gaps, 0 < x ∧ x ≤ L/2) :
    (n:ℝ) * (δ/d + effective d l.gaps - 1) ≤
      8 * ((pending.length:ℝ) + l.word.length) := by
  induction l generalizing t δ p pending with
  | nil =>
    rw [Timeline.gaps_nil, effective_nil, add_zero, Timeline.word_nil, List.length_nil,
      Nat.cast_zero, add_zero]
    have h₀ : δ/d < 1 := (div_lt_one hd).mpr hshort
    exact (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (sub_nonpos.mpr h₀.le)).trans
      (by positivity)
  | cons z l ih =>
    obtain ⟨hz,hcap⟩ := hg z.gap List.mem_cons_self
    have hg' : ∀ x ∈ Timeline.gaps l, 0 < x ∧ x ≤ L/2 := fun x hx => hg x (List.mem_cons_of_mem _ hx)
    have ht : Timeline.Along F (t+(δ + z.gap)) (p ++ (pending ++ z.gates)) l := by
      simpa only [add_assoc, List.append_assoc] using hl.tail
    rw [Timeline.gaps_cons, effective_cons, Timeline.word_cons, List.length_append,
      Nat.cast_add]
    by_cases hc : d ≤ δ + z.gap
    · have hbound := hf _ _ _ _ hc (by linarith) hstart ht.start
      rw [List.length_append] at hbound
      have hcost : (n:ℝ) ≤ 4 * ((pending.length:ℝ) + z.gates.length) := by
        exact_mod_cast hbound
      have hsum := ih (δ:=0) le_rfl hd ht.start [] (by simpa using ht) hg'
      simp only [zero_div, zero_add, List.length_nil, Nat.cast_zero] at hsum
      have hpaid : (n:ℝ) * (δ/d + min 1 (z.gap/d)) ≤
          8 * ((pending.length:ℝ) + z.gates.length) := by
        apply (mul_le_mul_of_nonneg_left
          (add_le_add ((div_lt_one hd).mpr hshort).le (min_le_left 1 (z.gap/d)))
          (Nat.cast_nonneg n)).trans
        linarith
      linarith only [hpaid,hsum]
    · have hsum := ih (add_nonneg hδ hz.le) (lt_of_not_ge hc) hstart
        (pending ++ z.gates) ht hg'
      rw [List.length_append, Nat.cast_add, add_div] at hsum
      have hmin := mul_le_mul_of_nonneg_left (min_le_right 1 (z.gap/d)) (Nat.cast_nonneg n)
      linarith only [hsum,hmin]

theorem Floor.irregular (hf : Floor F n d L) (hd : 0 < d) (hL : d ≤ L/2)
    (hl : l.Along F t p) (hg : ∀ x ∈ l.gaps, 0 < x ∧ x ≤ L/2) :
    n * (effective d l.gaps - 1) / 8 ≤ (l.word.length:ℝ) := by
  have h := hf.pending hd hL (δ:=0) le_rfl hd hl.start [] (l:=l) (by simpa using hl) hg
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 8), mul_comm (l.word.length:ℝ)]
  simpa using h

end CoulombDynamics.Returns
