module

public import CoulombDynamics.Leaf.Padding

/-!
# Arithmetic decoding of whole copies

The kept prefix consists of complete copies of the legal address set.
Within that prefix division gives the unchanged copy number and the
remainder gives the underlying address.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator


namespace Slots

variable {α : Type*} {n P : ℕ} (e : α ≃ Fin n) (hn : 0 < n) (h : n ≤ P)

def fresh (n P i : ℕ) := i < (P/n)*n

instance (n P i : ℕ) : Decidable (fresh n P i) := inferInstanceAs (Decidable (i < P/n*n))

def digit {n : ℕ} (hn : 0 < n) (i : ℕ) : Fin n := ⟨i%n, Nat.mod_lt i hn⟩

theorem pack_val (t : Fin (P/n)) (a : α) :
    ((repeated e hn h).pack (t,a)).val = (e a).val + n*t.val := rfl

theorem pack_read_val (i : Fin P) :
    ((repeated e hn h).pack ((repeated e hn h).read i)).val = i.val % ((P/n)*n) := by
  let x := (initial (Nat.mul_pos (copies_pos hn h) hn) (Nat.div_mul_le_self P n)).read i
  let j := (Equiv.prodCongr (Equiv.refl (Fin (P/n))) e).trans finProdFinEquiv
  change (j (j.symm x)).val = x.val
  rw [j.apply_symm_apply]

theorem valid_iff (i : Fin P) :
    (repeated e hn h).pack ((repeated e hn h).read i) = i ↔ fresh n P i.val := by
  rw [← Fin.val_inj,pack_read_val,fresh]
  exact ⟨fun he => he ▸ (Nat.mod_lt i.val (Nat.mul_pos (copies_pos hn h) hn)),
    Nat.mod_eq_of_lt⟩

theorem read_snd (i : Fin P) (hi : fresh n P i.val) :
    ((repeated e hn h).read i).2 = e.symm (digit hn i.val) := by
  apply congrArg e.symm
  apply Fin.ext
  change (i.val % ((P/n)*n)) % n = i.val % n
  rw [Nat.mod_eq_of_lt hi]

theorem read_first (i : Fin P) (hi : fresh n P i.val) :
    ((repeated e hn h).read i).1.val = i.val / n := by
  change (i.val % ((P/n)*n)) / n = i.val / n
  rw [Nat.mod_eq_of_lt hi]

theorem replace_val (i : Fin P) (a : α) (hi : fresh n P i.val) :
    ((repeated e hn h).pack (((repeated e hn h).read i).1,a)).val =
      (e a).val + n*(i.val / n) := by
  rw [pack_val,read_first _ _ _ _ hi]

end Slots
end CoulombDynamics.Leaf
