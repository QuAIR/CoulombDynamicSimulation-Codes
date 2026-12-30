module

public import CoulombDynamics.Workspace.Signed

/-!
# Reversible population counts with a certified carry bound
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Sampling

open Execution Network

variable {I α : Type} [Fintype I] [DecidableEq I]

def expand (w : ℕ) (b : Network I Unit) :=
  chooseWord b (constant I (digits w 1)) (constant I (0 : Word w))

theorem value_expand {w : ℕ} (hw : 0 < w) (b : Network I Unit) (x : Bits I) :
    value ((expand w b).run x) = (b.run x ()).val := by
  have h : 1 < 2^w := (Nat.succ_le_of_lt hw).trans_lt (Nat.lt_two_pow_self)
  have : b.run x () = 0 ∨ b.run x () = 1 := by generalize b.run x () = v; fin_cases v <;> decide
  rcases this with he|he <;> simp [expand, he, Nat.mod_eq_of_lt h]

def population (w : ℕ) (f : α → Network I Unit) : List α → Network I (Fin w)
  | [] => constant I 0
  | a::l => ((expand w (f a)).fork (population w f l)).thenNet (add w)

theorem pop_le (f : α → Network I Unit) (x : Bits I) (l : List α) :
    (l.map fun a => ((f a).run x ()).val).sum ≤ l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons]
    have he : ((f a).run x ()).val < 2 := (f a).run x () |>.isLt
    omega

theorem value_population {w : ℕ} (f : α → Network I Unit) (x : Bits I)
    (l : List α) (hl : l.length < 2^w) :
    value ((population w f l).run x) = (l.map fun a => ((f a).run x ()).val).sum := by
  induction l with
  | nil => simp [population]
  | cons a l ih =>
    have hw : 0 < w := by
      by_contra! he
      simp [Nat.eq_zero_of_le_zero he] at hl
    have he := (pop_le f x (a::l)).trans_lt hl
    rw [List.map_cons, List.sum_cons] at he
    rw [population,run_thenNet,run_fork,value_add,value_expand hw,ih ((Nat.lt_succ_self l.length).trans hl),
      Nat.mod_eq_of_lt he,List.map_cons,List.sum_cons]

theorem size_population {A w : ℕ} (f : α → Network I Unit) (hf : ∀ i, (f i).size ≤ A)
    (l : List α) :
    (population w f l).size ≤ w + l.length * (A + 13*w^2 + 87*w + 7) := by
  induction l with
  | nil => simp [population]
  | cons a l ih =>
    have h := size_chooseWord (f a) (constant I (digits w 1)) (constant I (0 : Word w))
    simp only [size_constant, Fintype.card_fin] at h
    simp only [population,size_thenNet,size_fork,Fintype.card_sum,Fintype.card_fin,
      List.length_cons,expand]
    rw [Nat.succ_mul]
    have := size_add w
    have := hf a
    omega

end CoulombDynamics.Workspace.Sampling
