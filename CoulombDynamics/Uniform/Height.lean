module

public import CoulombDynamics.Uniform.Pi

/-!
# Rational data for the generator

The numerator is signed. No reduction to lowest terms is required. Every
closure lemma gives the actual unreduced integer operation as its witness.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Uniform

open Model CoulombDynamics.Frame

def Height (w : ℕ) (x : ℝ) : Prop :=
  ∃ (a : ℤ) (d : ℕ), 0 < d ∧ a.natAbs ≤ 2^w ∧ d ≤ 2^w ∧ x = a / (d : ℝ)

namespace Height

variable {w v : ℕ} {x y : ℝ}

theorem mono (h : Height w x) (hle : w ≤ v) : Height v x := by
  obtain ⟨a,d,hd,ha,hb,he⟩ := h
  have hm : (2 : ℕ)^w ≤ 2^v := Nat.pow_le_pow_right (by decide) hle
  exact ⟨a,d,hd,ha.trans hm,hb.trans hm,he⟩

theorem of_int (a : ℤ) (h : a.natAbs ≤ 2^w) : Height w a :=
  ⟨a,1,by decide,h,one_le_pow₀ (by decide),by simp⟩

theorem of_nat (a : ℕ) (h : a ≤ 2^w) : Height w a := by
  simpa only [Int.cast_natCast] using of_int (w:=w) (a:ℤ) h

theorem zero (w : ℕ) : Height w 0 := by simpa using of_nat 0 (Nat.zero_le (2^w))

theorem one (w : ℕ) : Height w 1 := by
  simpa using of_nat 1 (one_le_pow₀ (by decide : 1 ≤ (2:ℕ)) (n:=w))

theorem of_nonneg (hx : 0 ≤ x) (h : Height w x) :
    ∃ a d : ℕ, 0 < d ∧ a ≤ 2^w ∧ d ≤ 2^w ∧ x = a / (d:ℝ) := by
  obtain ⟨a,d,hd,ha,hb,rfl⟩ := h
  refine ⟨a.natAbs,d,hd,ha,hb,?_⟩
  have hh := (le_div_iff₀ (by positivity : (0:ℝ)<d)).mp hx
  rw [zero_mul] at hh
  rw [Nat.cast_natAbs,Int.cast_abs,abs_of_nonneg hh]

theorem neg (h : Height w x) : Height w (-x) := by
  obtain ⟨a,d,hd,ha,hb,rfl⟩ := h
  exact ⟨-a,d,hd,by simpa using ha,hb,by rw [Int.cast_neg,neg_div]⟩

theorem add (h : Height w x) (k : Height v y) : Height (w+v+1) (x+y) := by
  obtain ⟨a,d,hd,ha,hb,rfl⟩ := h
  obtain ⟨b,e,he,hc,hf,rfl⟩ := k
  refine ⟨a*e+d*b,d*e,Nat.mul_pos hd he,?_,?_,?_⟩
  · refine (Int.natAbs_add_le _ _).trans ?_
    rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast,pow_succ,pow_add,
      Nat.mul_two]
    exact Nat.add_le_add (Nat.mul_le_mul ha hf) (Nat.mul_le_mul hb hc)
  · rw [pow_succ,pow_add,Nat.mul_two]
    exact (Nat.mul_le_mul hb hf).trans (Nat.le_add_right _ _)
  · push_cast
    exact div_add_div _ _ (by positivity) (by positivity)

theorem sub (h : Height w x) (k : Height v y) : Height (w+v+1) (x-y) := by
  rw [sub_eq_add_neg]
  exact h.add k.neg

theorem mul (h : Height w x) (k : Height v y) : Height (w+v) (x*y) := by
  obtain ⟨a,d,hd,ha,hb,rfl⟩ := h
  obtain ⟨b,e,he,hc,hf,rfl⟩ := k
  refine ⟨a*b,d*e,Nat.mul_pos hd he,?_,?_,?_⟩
  · rw [Int.natAbs_mul,pow_add]; exact Nat.mul_le_mul ha hc
  · rw [pow_add]; exact Nat.mul_le_mul hb hf
  · push_cast; rw [div_mul_div_comm]

theorem pow (h : Height w x) (n : ℕ) : Height (w*n) (x^n) := by
  induction n with
  | zero => rw [pow_zero]; exact one _
  | succ n ih => rw [pow_succ,Nat.mul_succ]; exact ih.mul h

theorem inv (h : Height w x) : Height w x⁻¹ := by
  have aux {y : ℝ} (h' : Height w y) (hy : 0 < y) : Height w y⁻¹ := by
    obtain ⟨a,d,hd,ha,hb,rfl⟩ := of_nonneg hy.le h'
    have ha' : 0 < a := Nat.pos_of_ne_zero (fun he => by simp [he] at hy)
    exact ⟨(d:ℤ),a,ha',hb,ha,by simp⟩
  rcases lt_trichotomy 0 x with hh|rfl|hh
  · exact aux h hh
  · simpa using zero w
  · simpa using (aux h.neg (neg_pos.mpr hh)).neg

theorem div (h : Height w x) (k : Height v y) : Height (w+v) (x/y) := by
  rw [div_eq_mul_inv]
  exact h.mul k.inv

theorem max (h : Height w x) (k : Height w y) : Height w (Max.max x y) := by
  rcases le_total x y with he|he
  · rwa [max_eq_right he]
  · rwa [max_eq_left he]

theorem bound (h : Height w x) : |x| ≤ 2^w := by
  obtain ⟨a,d,hd,ha,_,rfl⟩ := h
  rw [abs_div,abs_of_pos (by positivity : (0:ℝ)<d)]
  apply (div_le_self (abs_nonneg _) (by exact_mod_cast hd)).trans
  rw [← Int.cast_abs,← Nat.cast_natAbs]
  exact_mod_cast ha

end Height

end CoulombDynamics.Uniform
