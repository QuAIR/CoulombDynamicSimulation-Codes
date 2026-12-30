module

public import CoulombDynamics.Leaf.Toggle
public import CoulombDynamics.Leaf.CenterPath

/-!
# Reversal of homogeneous averaged insertions

Extending an allocation leaves the used address untouched. The toggle
on an unused part is compatible with either direction of any insertion.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Frame

variable {ι α β : Type*} [DecidableEq ι] {m J q d e j k : ℕ} {a D : ℝ}

def toggleSyntax : Syntax m J q d k → Syntax m J q d k := Prod.map id toggleTag

def Insertions.Returns {F : Table β ι k} (B : Insertions m J q D a d F) : Prop :=
  ∀ w, (B w).Returns toggleSyntax

def TablePath.Returns {F : Table β ι k} (B : TablePath m J D a F) : Prop :=
  ∀ w, (B w).Returns toggleTag

theorem Scaled.Returns.blend [Fintype α] [DecidableEq α] [Nonempty α]
    {Z : ℕ → Matrix ι ι ℂ} (hd : d ≤ q) (F : ∀ i : Fin (d+1), Scaled ι α a (Z i.val))
    {f : α → α} (h : ∀ i, (F i).Returns f) :
    (Scaled.blend hd F).Returns (Prod.map id f) := by
  unfold Scaled.blend
  apply Scaled.Returns.cast
  apply Scaled.Returns.factor
  apply Scaled.Returns.binarySelect
  exact h

theorem Scaled.Returns.chooseControl [Fintype α] [DecidableEq α] [Nonempty α]
    {Z : ℕ → Matrix ι ι ℂ} {l : ℕ} (hd : d ≤ q)
    (F : ∀ i : Fin (d+1), Scaled ι (Controls q l × α) a (Z i.val))
    {f : α → α} (h : ∀ i, (F i).Returns (Prod.map id f)) :
    (Scaled.chooseControl hd F).Returns (Prod.map id f) := by
  unfold Scaled.chooseControl
  exact (Scaled.Returns.blend hd F h).rename _ _ (fun _ => rfl)

theorem Scaled.Returns.tag {X : Matrix ι ι ℂ} {B : Scaled ι (ChainCoins m J k) a X}
    (h : B.Returns toggleChain) : B.tag.Returns toggleTag :=
  (h.unused toggleFlags).rename (decorate _ _ _) toggleTag (by intro; rfl)

theorem Insertions.Returns.cast {F : Table β ι k} {B : Insertions m J q D a d F}
    (h : B.Returns) {l : ℕ} (hk : k = l) : (B.cast hk).Returns := by
  subst l
  exact h

theorem Insertions.Returns.extend {F : Table β ι k} {B : Insertions m J q D a d F}
    (h : B.Returns) (he : d ≤ e) (ha : 0 < a) (hD : 0 < D) :
    (B.extend he ha hD).Returns := by
  intro w
  unfold Insertions.extend
  apply Scaled.Returns.relax
  exact ((h w).unused id).rename _ toggleSyntax (by intro; rfl)

theorem TablePath.Returns.begin {F : Table β ι k} {B : TablePath m J D a F}
    (h : B.Returns) (q : ℕ) : (B.begin q).Returns := by
  intro w
  exact (h w).unused id

theorem TablePath.Returns.combine [Fintype ι] {F : Table β ι k} {K : Table β ι (j+1)}
    {B : ∀ w, Scaled ι (ChainCoins m J (j+1)) (a^(j+1)) (K w)}
    {C : TablePath m J D a F} (h : ∀ w, (B w).Returns toggleChain)
    (g : C.Returns) (ha : 0 < a) (hD : 0 < D) :
    (TablePath.combine B C ha hD).Returns := by
  intro w
  unfold TablePath.combine
  apply Scaled.Returns.relax
  exact (((h _).bracket (g _)).unused toggleFlags).rename _ _ tag_toggle

theorem Insertions.Returns.average (hd : d ≤ q)
    {F : ℕ → Table β ι k} {B : ∀ j, j ≤ d → Insertions m J q D a d (F j)}
    (h : ∀ j hj, (B j hj).Returns) : (Insertions.average hd B).Returns := by
  intro w
  unfold Insertions.average
  apply Scaled.Returns.cast
  exact Scaled.Returns.chooseControl (Z:=fun i => F i w) hd
    (fun i => B i (Nat.le_of_lt_succ i.isLt) w) (fun _ => h _ _ _)

end CoulombDynamics.Leaf
