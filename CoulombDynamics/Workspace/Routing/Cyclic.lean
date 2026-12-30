module

public import CoulombDynamics.Workspace.Routing.Layers

/-!
# Bitonic split by threshold sets

For every threshold the rows below it form one cyclic interval. Comparing
opposite positions projects this interval onto the half-size cycle. The
minimum and maximum halves have lengths min(length,n) and length-n.
-/

@[expose] public section
noncomputable section

namespace CoulombDynamics.Workspace.Routing

open Finset

variable {k : ℕ} {x : Rows (k+1) ℕ}

def Cyclic (x : Rows k ℕ) : Prop :=
  ∀ z, ∃ a l : ℕ, l ≤ 2^k ∧ ∀ i, x i < z ↔ (i.val+a) % (2^k) < l

def lows (x : Rows (k+1) ℕ) : Rows k ℕ := fun i => min (x (front i)) (x (back i))
def highs (x : Rows (k+1) ℕ) : Rows k ℕ := fun i => max (x (front i)) (x (back i))

theorem opposite {n l : ℕ} (hn : 0 < n) (s : ℕ) :
    ((s % (n+n) < l ∨ (n+s) % (n+n) < l) ↔ s % n < min l n) ∧
    ((s % (n+n) < l ∧ (n+s) % (n+n) < l) ↔ s % n < l-n) := by
  rw [← Nat.mod_mod_of_dvd s (show n ∣ n+n from dvd_add dvd_rfl dvd_rfl)]
  rw [← Nat.add_mod_mod]
  generalize he : s % (n+n) = y
  have hy : y < n+n := he ▸ Nat.mod_lt s (by omega)
  by_cases h : y < n
  · rw [Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (show n+y < n+n by omega)]
    omega
  rw [Nat.mod_eq_sub_mod (show n ≤ y by omega), Nat.mod_eq_of_lt (show y-n < n by omega),
    Nat.mod_eq_sub_mod (show n+n ≤ n+y by omega),
    Nat.mod_eq_of_lt (show n+y-(n+n) < n+n by omega)]
  omega

theorem Cyclic.split (h : Cyclic x) (z : ℕ) :
    ∃ a l : ℕ, l ≤ 2^k+2^k ∧
    (∀ i, lows x i < z ↔ (i.val+a) % (2^k) < min l (2^k)) ∧
    (∀ i, highs x i < z ↔ (i.val+a) % (2^k) < l-2^k) := by
  obtain ⟨a,l,hl,he⟩ := h z
  have h₁ : 2^(k+1)=2^k+2^k := by rw [pow_succ, mul_two]
  refine ⟨a,l,hl.trans_eq h₁,fun i => ?_,fun i => ?_⟩
  · rw [lows, min_lt_iff, he, he, val_front, val_back, add_assoc]
    conv_lhs => simp only [h₁]
    exact (opposite (by positivity) _).1
  rw [highs, max_lt_iff, he, he, val_front, val_back, add_assoc]
  conv_lhs => simp only [h₁]
  exact (opposite (by positivity) _).2

theorem Cyclic.lower (h : Cyclic x) : Cyclic (lows x) := by
  intro z
  obtain ⟨a,l,_,hl,_⟩ := h.split z
  exact ⟨_,_,min_le_right _ _,hl⟩

theorem Cyclic.upper (h : Cyclic x) : Cyclic (highs x) := by
  intro z
  obtain ⟨a,l,hl,_,hh⟩ := h.split z
  exact ⟨a,l-2^k,by omega,hh⟩

theorem Cyclic.separated (h : Cyclic x) (i j : Index k) :
    lows x i ≤ highs x j := by
  by_contra! hlt
  obtain ⟨a,l,_,hl,hh⟩ := h.split (lows x i)
  have h₁ := (hh j).mp hlt
  have h₂ := mt (hl i).mpr (lt_irrefl _)
  have h₃ := Nat.mod_lt (i.val+a) (show 0 < 2^k by positivity)
  omega

theorem mono_cut {y : Rows k ℕ} (h : Monotone y) (z : ℕ) :
    ∃ l : ℕ, l ≤ 2^k ∧ ∀ i, y i < z ↔ i.val < l := by
  let s := univ.filter fun i => y i < z
  by_cases hs : s.Nonempty
  · obtain ⟨j,hj,hj'⟩ := s.exists_max_image Fin.val hs
    refine ⟨j.val+1,j.isLt,fun i => ⟨fun hi => Nat.lt_succ_of_le
      (hj' i (mem_filter.mpr ⟨mem_univ _,hi⟩)),fun hi => ?_⟩⟩
    exact lt_of_le_of_lt (h (show i ≤ j from Nat.le_of_lt_succ hi)) (mem_filter.mp hj).2
  refine ⟨0,Nat.zero_le _,fun i => iff_of_false (fun hi => hs ?_) (Nat.not_lt_zero _)⟩
  exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩

theorem anti_cut {y : Rows k ℕ} (h : Antitone y) (z : ℕ) :
    ∃ l : ℕ, l ≤ 2^k ∧ ∀ i, y i < z ↔ 2^k ≤ i.val + l := by
  have he : Monotone (y ∘ Fin.rev) := fun _ _ hle => h (Fin.rev_le_rev.mpr hle)
  obtain ⟨l,hl,hi⟩ := mono_cut he z
  refine ⟨l,hl,fun i => ?_⟩
  have hh := hi i.rev
  simp only [Function.comp_apply, Fin.rev_rev, Fin.val_rev] at hh
  omega

theorem cyclic_join (hf : Monotone (x ∘ front)) (hb : Antitone (x ∘ back)) : Cyclic x := by
  intro z
  obtain ⟨l,hl,hi⟩ := mono_cut hf z
  obtain ⟨r,hr,hj⟩ := anti_cut hb z
  refine ⟨r,l+r,by rw [pow_succ, mul_two]; omega,?_⟩
  apply half_cases
  · intro i
    change (x ∘ front) i < _ ↔ _
    rw [hi, val_front, Nat.mod_eq_of_lt (show i.val+r < 2^(k+1) by
      rw [pow_succ, mul_two]; omega)]
    omega
  intro i
  change (x ∘ back) i < _ ↔ _
  rw [hj, val_back]
  have hn : 2^(k+1)=2^k+2^k := by rw [pow_succ, mul_two]
  by_cases h : 2^k+i.val+r < 2^(k+1)
  · rw [Nat.mod_eq_of_lt h]; omega
  rw [Nat.mod_eq_sub_mod (le_of_not_gt h), Nat.mod_eq_of_lt (by omega)]
  omega

end CoulombDynamics.Workspace.Routing
