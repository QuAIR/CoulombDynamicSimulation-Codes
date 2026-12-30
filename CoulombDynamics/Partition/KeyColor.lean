module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Partition.ControlWord

/-!
# Dynamic color lookup with the coherent interpolation label
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.ControlWord

open Execution Workspace Workspace.Network ColorWord Natural Seed
open scoped Classical

variable {N Q P w : ℕ}

abbrev SeedWires (N Q P : ℕ) := Fin (2*Q*P) × Fin (commonField N Q).digits
abbrev Internal (N Q P : ℕ) := Bus (SeedWires N Q P) (innerCount Q)
abbrev InternalName (N Q P : ℕ) := Name (SeedWires N Q P) (innerCount Q)
abbrev Input (N Q P w : ℕ) := Internal N Q P ⊕ Fin w

def args (N Q P w : ℕ) : Network (Input N Q P w) ((commonField N Q).Input (2*Q*P)) :=
  ((Network.route Sum.inr).thenNet (Network.resize w (commonField N Q).digits)).fork
    (Network.route (fun i => .inl (.inl (.inl (.inl i)))))

def sample (N Q P w : ℕ) (i : Fin (innerCount Q)) : WordNet (Input N Q P w) w :=
  ((args N Q P w).thenNet ((commonField N Q).site (2*Q*P) (palette Q i))).thenNet
    (Network.resize (commonField N Q).digits w)

def matchesNode (N Q P w : ℕ) (i : Fin (innerCount Q)) : Network (Input N Q P w) Unit :=
  (Network.route Sum.inl).thenNet (identifies _ i)

def tint (N Q P w : ℕ) : WordNet (Input N Q P w) w :=
  Row.choose (matchesNode N Q P w) (sample N Q P w) (Address.entries _)

theorem args_eval (a : InternalName N Q P) (x : Fin (2*N)) (hx : x.val < 2^w) :
    (args N Q P w).run (Sum.elim (key _ _ a) (digits w x.val)) =
      Sum.elim (digits (commonField N Q).digits x.val) a.1.1 := by
  rw [args,run_fork,run_thenNet,run_route,run_resize,run_route]
  have he : Sum.elim (key _ _ a) (digits w x.val) ∘ Sum.inr = digits w x.val := rfl
  rw [he,value_digits,Nat.mod_eq_of_lt hx]
  exact congrArg (Sum.elim _) (key_parts a).1

theorem max_word (hQ : 128 ≤ Q) (hw : Q ≤ w) : maxColors Q < 2^w := by
  have hm := (maxColors_bounds (Q := Q) (by omega)).2
  have ha : 2 ^ 17 * (Q : ℝ) ^ 4 ≤ 2 ^ Q := (fourth_power_absorbed hQ).trans
    (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
  have ha' : 2^17 * Q^4 ≤ 2^Q := by exact_mod_cast ha
  have hlt : 8192 * Q^4 < 2^17 * Q^4 :=
    Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
  exact hm.trans_lt (hlt.trans_le (ha'.trans (Nat.pow_le_pow_right (by decide) hw)))

theorem max_field (hN : 0 < N) (hQ : 4 ≤ Q) : maxColors Q < 2^(commonField N Q).digits := by
  have hpos : 0 < maxColors Q := by have := maxColors_ge hQ; omega
  have h := commonField_size N Q _ le_rfl
  unfold requirement at h
  exact (lt_mul_of_one_lt_left hpos (by omega : 1 < 2*N)).trans_le
    ((Nat.le_mul_of_pos_right _ (by positivity)).trans h)

variable [NeZero Q] {V : Type}

def painting (idx : V ↪ Fin (2*N)) (i : Fin (innerCount Q)) (a : Bits (SeedWires N Q P)) :
    V → ZMod (palette Q i) :=
  actual (palette Q i) (commonField N Q).index
    ((commonField N Q).address idx (commonField_addresses N Q))
    ((commonField N Q).coefficients (2*Q*P) a)

theorem tint_eval (hN : 0 < N) (hQ : 128 ≤ Q) (idx : V ↪ Fin (2*N)) (v : V) (hx : (idx v).val < 2^w)
    (i : Fin (innerCount Q)) (a : Bits (SeedWires N Q P)) (t : Fin 4) :
    (tint N Q P w).run (Sum.elim (key _ _ ((a,.inl i),t)) (digits w (idx v).val)) =
      digits w (painting idx i a v).val := by
  have hq : 4 ≤ Q := by omega
  have hb := (palette_high hq i).trans_lt (max_field hN hq)
  unfold tint
  rw [Row.choose_some _ _ _ _ i (by simp) ?_]
  · rw [sample,run_thenNet,run_thenNet,args_eval _ _ hx,
      (commonField N Q).run_address hb idx (commonField_addresses N Q) v a,
      run_resize,value_digits]
    change digits w ((painting idx i a v).val % _) = _
    rw [Nat.mod_eq_of_lt ((ZMod.val_lt _).trans hb)]
  · intro j
    change (identifies _ j).run (key _ _ ((a,.inl i),t)) () = 1 ↔ j = i
    rw [matchesLabel]
    simp

end CoulombDynamics.Partition.ControlWord
