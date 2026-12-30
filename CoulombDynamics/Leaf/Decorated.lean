module

public import CoulombDynamics.Leaf.ClosedPath

/-!
# Branch controls for conjugated chains

Each collision reserves one outer commutator bit. The inner inverse
chains already carry their own sign bits. The capacity of a control
word is shared by all smaller orders.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Frame

abbrev Tagged (m J k : ℕ) := Fin k → Fin 2 × Stage m J
abbrev Choice (q : ℕ) := Fin (binarySize (q+1))
abbrev Controls (q d : ℕ) := Fin d → Choice q
abbrev Syntax (m J q d k : ℕ) := Controls q d × Tagged m J k

def prependHead (A : Type*) (X : Type*) (j : ℕ) :
    (Fin j → A) × A × X ≃ (Fin (j+1) → A) × X where
  toFun x := (Fin.cons x.2.1 x.1, x.2.2)
  invFun y := (Fin.tail y.1, y.1 0, y.2)
  left_inv x := by simp
  right_inv y := by simp

def decorate (m J k : ℕ) : (Fin k → Fin 2) × ChainCoins m J k ≃ Tagged m J k :=
  (Equiv.arrowProdEquivProdArrow _ _ _).symm

def tagJoin (m J j k : ℕ) :
    (Fin j → Fin 2) × Fin 2 × ChainCoins m J (j+1) × Tagged m J k ≃ Tagged m J (j+1+k) :=
  (prependHead _ _ _).trans ((Equiv.prodAssoc _ _ _).symm.trans
    ((Equiv.prodCongr (decorate _ _ _) (Equiv.refl _)).trans (Fin.appendEquiv _ _)))

def prependChoice (q d : ℕ) (X : Type*) : Choice q × Controls q d × X ≃ Controls q (d+1) × X :=
  (Equiv.prodAssoc _ _ _).symm.trans
    (Equiv.prodCongr (Fin.consEquiv (fun _ => Choice q)) (Equiv.refl _))

def extendControls (q d e : ℕ) (h : d ≤ e) (X : Type*) :
    Controls q (e-d) × Controls q d × X ≃ Controls q e × X :=
  (Equiv.prodAssoc _ _ _).symm.trans
    (Equiv.prodCongr ((Fin.appendEquiv _ _).trans
      (Equiv.arrowCongr (finCongr (Nat.sub_add_cancel h)) (Equiv.refl _))) (Equiv.refl _))

variable {ι α β : Type*} [DecidableEq ι] {m J k j q d e : ℕ}
  {a D : ℝ} {X : Matrix ι ι ℂ}

def Scaled.blend [Fintype α] [DecidableEq α] [Nonempty α] {Z : ℕ → Matrix ι ι ℂ}
    (hd : d ≤ q) (F : ∀ i : Fin (d+1), Scaled ι α a (Z i.val)) :
    Scaled ι (Choice q × α) (2*a) (((d : ℝ)+1)⁻¹ • ∑ i ∈ Finset.range (d+1), Z i) := by
  let B := Scaled.binarySelect F (Equiv.refl _) (Nat.succ_pos d)
    ((Nat.succ_le_succ hd).trans (binarySize_ge _))
  refine (B.factor ((d:ℝ)+1)⁻¹).cast ?_ ?_
  · push_cast
    field_simp
  · rw [Fin.sum_univ_eq_sum_range]

def Scaled.chooseControl [Fintype α] [DecidableEq α] [Nonempty α]
    {Z : ℕ → Matrix ι ι ℂ} {l : ℕ} (hd : d ≤ q)
    (F : ∀ i : Fin (d+1), Scaled ι (Controls q l × α) a (Z i.val)) :
    Scaled ι (Controls q (l+1) × α) (2*a)
      (((d : ℝ)+1)⁻¹ • ∑ i ∈ Finset.range (d+1), Z i) :=
  (Scaled.blend hd F).rename (prependChoice _ _ _)

def Scaled.tag (B : Scaled ι (ChainCoins m J k) a X) :
    Scaled ι (Tagged m J k) a X :=
  (B.unused (Fin k → Fin 2)).rename (decorate m J k)

def insertionCost (D a : ℝ) (d k : ℕ) := (2:ℝ)^d * (D^2 * (2*a)^k)

/-- Each homogeneous term has the same declared wire layout. -/
abbrev TablePath (m J : ℕ) (D a : ℝ) (F : Table β ι k) :=
  ∀ w, Scaled ι (Tagged m J k) (D^2 * (2*a)^k) (F w)

abbrev Insertions (m J q : ℕ) (D a : ℝ) (d : ℕ) (F : Table β ι k) :=
  ∀ w, Scaled ι (Syntax m J q d k) (insertionCost D a d k) (F w)

def Insertions.cast {l : ℕ} {F : Table β ι k} (B : Insertions m J q D a d F)
    (hk : k = l) : Insertions m J q D a d (degreeCast hk F) := by
  subst l
  exact B

def Insertions.extend {F : Table β ι k} (B : Insertions m J q D a d F) (h : d ≤ e)
    (ha : 0 < a) (hD : 0 < D) : Insertions m J q D a e F := by
  intro w
  let P := ((B w).unused (Controls q (e-d))).rename (extendControls q _ _ h _)
  exact P.relax (by unfold insertionCost; positivity)
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) h) (by positivity))
    (by unfold insertionCost; positivity)

def TablePath.begin (q : ℕ) {F : Table β ι k} (B : TablePath m J D a F) :
    Insertions m J q D a 0 F := fun w =>
  ((B w).unused (Controls q 0)).cast (by simp [insertionCost]) rfl

def TablePath.combine [Fintype ι] {F : Table β ι k} {K : Table β ι (j+1)}
    (B : ∀ w, Scaled ι (ChainCoins m J (j+1)) (a^(j+1)) (K w))
    (C : TablePath m J D a F) (ha : 0 < a) (hD : 0 < D) :
    TablePath m J D a (joinTable K F) := by
  intro w
  let z := (Fin.appendEquiv (j+1) k).symm w
  let P := (((B z.1).bracket (C z.2)).unused (Fin j → Fin 2)).rename (tagJoin m J j k)
  exact P.relax (by positivity) (nested_scale ha.le j k) (by positivity)

end CoulombDynamics.Leaf
