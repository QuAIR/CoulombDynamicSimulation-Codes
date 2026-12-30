module

public import CoulombDynamics.Uniform.Stream.FieldMachine

/-!
# Recursive tower multiplication and the structure bits

Five lower-field products suffice at a level. The high-high product
is saved and used twice. Only integer operations on packed words
are used to generate an entry.
-/

@[expose] public section
namespace CoulombDynamics.Uniform.Field

open Partition.Seed Partition.Seed.BinaryField Workspace

def level (B q : ℕ) (mul : ℕ → ℕ → ℕ) (x y : ℕ) : ℕ :=
  let p := exec parts B (bank x y 0 0 0 q)
  let hh := mul (p .b) (p .d)
  let ll := mul (p .a) (p .c)
  let ah := mul (p .e) hh
  let lh := mul (p .a) (p .d)
  let hl := mul (p .b) (p .c)
  exec join B (bank ll ah lh hl hh q) .a

def product (B : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, x, y => exec binary B (two x y) .a
  | n+1, x, y => level B (scale B n) (product B n) x y

def maskValue (B n i j m : ℕ) :=
  let x := product B n (basisMask B i) (basisMask B j)
  exec extract B (two x (basisMask B m)) .a

def mask (B n i j m : ℕ) : Fin 2 := Fin.ofNat 2 (maskValue B n i j m)

variable {D : BinaryField} {B n : ℕ}

theorem within (h : D.digits ≤ B) (x : D.carrier) :
    word D x ≤ 2^B := (word_lt _ _).le.trans (Nat.pow_le_pow_right (by decide) h)

theorem level_eq (h : D.digits + D.digits ≤ B) (ha : 2^D.digits / 2 = word D D.anchor)
    {mul : ℕ → ℕ → ℕ} (hm : ∀ x y : D.carrier, mul (word D x) (word D y) = word D (x*y))
    (x y : D.Extension) :
    level B (2^D.digits) mul (word D.next x) (word D.next y) = word D.next (x*y) := by
  have hd : D.digits ≤ B := by omega
  have hq : 2^D.digits ≤ 2^B := Nat.pow_le_pow_right (by decide) hd
  have hn : D.next.digits ≤ B := h
  have he := parts_eq (within hn x) (within hn y) hq
  rw [split_low,split_high,split_low,split_high,ha] at he
  simp only [level,he,bank,hm]
  rw [join_eq (within hd _) (within hd _) (within hd _) (within hd _) (within hd _) hq,
    extension_product]

theorem base_eq (x y : base.carrier) :
    word base x * word base y = word base (x*y) := by
  exact (show ∀ a b : ZMod 2, word base a * word base b = word base (a*b) by decide) x y

theorem product_eq (h : (tower n).digits ≤ B) (x y : (tower n).carrier) :
    product B n (word (tower n) x) (word (tower n) y) = word (tower n) (x*y) := by
  induction n with
  | zero =>
    rw [product,binary_eq (within h x) (within h y)]
    exact base_eq x y
  | succ n ih =>
    change (tower n).digits + (tower n).digits ≤ B at h
    have hd : (tower n).digits ≤ B := by omega
    rw [product,scale_eq (show 2^n ≤ B by rwa [← tower_digits]),← tower_digits n]
    exact level_eq h (anchor_half n) (ih hd) x y

theorem maskValue_eq (h : (tower n).digits ≤ B) (i j m : Fin (tower n).digits) :
    maskValue B n i.val j.val m.val = ((tower n).entry i j m).val := by
  have hb (a : Fin (tower n).digits) := basisMask_eq (a.isLt.le.trans h)
  have hm : 2^m.val ≤ 2^B := Nat.pow_le_pow_right (by decide) (m.isLt.le.trans h)
  simp only [maskValue,hb,← word_basis (tower n) i,← word_basis (tower n) j,product_eq h]
  rw [extract_eq (within h _) hm]
  exact (digit_value _ _).symm

theorem mask_eq (h : (tower n).digits ≤ B) (i j m : Fin (tower n).digits) :
    mask B n i.val j.val m.val = (tower n).entry i j m := by
  apply Fin.ext
  rw [mask,maskValue_eq h]
  exact Nat.mod_eq_of_lt (Fin.isLt _)

end CoulombDynamics.Uniform.Field
