module

public import CoulombDynamics.Leaf.WalkTags

/-!
# Reel observations for averaged paths

Relabeling a degree or extending a block changes no cached data.
An average consumes one choice register, rejects incomplete copies,
and applies the exact rational weight of the selected term.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator

open CoulombDynamics.Model CoulombDynamics.Frame
open scoped Classical


namespace Pattern
open Walk Slots

variable {α σ V : Type*} {n m g s J q k j : ℕ} {pack : Label n σ → V} {t : Finset V}
  (P : Pattern α J q) (L : Lookup α pack t)

variable {d e i a : ℕ} {D c : ℝ} {F : Table (Label n σ) (Config n m g) k}
  {W U : Walk m α}

def TableRun (W : Walk m α) (B : TablePath m J D c F) (a s : ℕ) :=
  Realizes L W (B (P.edges L a k)) (P.labels a k) (Set.Ico a (a+k)) s k

def Run (W : Walk m α) (B : Insertions m J q D c d F) (a i s : ℕ) :=
  Realizes L W (B (P.edges L a k)) (P.coins i d a k) (Set.Ico a (a+k)) s k

def average (v : ℕ) (i : ℕ) (W : Walk m α) :=
  (W.times (pay (binarySize (q+1)) (v+1) (P.ctrl i).val)).times ((v:ℝ)+1)⁻¹

variable {P L}

theorem TableRun.begin {B : TablePath m J D c F} (h : P.TableRun L W B a s) (i : ℕ) :
    P.Run L W (B.begin q) a i s := by
  unfold Run TablePath.begin
  apply Realizes.cast
  exact Realizes.unused h (fetch P.ctrl i 0)

namespace Run

variable {B : Insertions m J q D c d F}

theorem cast (h : P.Run L W B a i s) {l : ℕ} (hk : k = l) :
    P.Run L W (B.cast hk) a i s := by subst l; exact h

theorem mpr {G : Table (Label n σ) (Config n m g) k}
    (he : Insertions m J q D c d G = Insertions m J q D c d F)
    (hg : G = F) (h : P.Run L W B a i s) :
    P.Run L W (Eq.mpr he B) a i s := by subst G; exact h

theorem extend (he : d ≤ e) (ha : 0 < c) (hD : 0 < D)
    (h : P.Run L W B a (i+(e-d)) s) :
    P.Run L W (B.extend he ha hD) a i s := by
  unfold Run Insertions.extend
  apply Realizes.relax
  refine Realizes.observe ?_ (P.ctrl_extend a i k he)
  apply Realizes.rename
  exact Realizes.unused h (fetch P.ctrl i (e-d))

theorem average (hd : d ≤ q)
    {Z : ℕ → Table (Label n σ) (Config n m g) k}
    {G : ∀ j, j ≤ d → Insertions m J q D c d (Z j)}
    (h : P.Run L W (G ((P.ctrl i).val % (d+1)) (Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos d)))) a (i+1) s) :
    P.Run L (P.average d i W) (Insertions.average hd G) a i s := by
  unfold Run Insertions.average Pattern.average
  apply Realizes.cast
  unfold Scaled.chooseControl
  refine Realizes.observe ?_ (P.ctrl_cons a i d k)
  apply Realizes.rename
  unfold Scaled.blend
  apply Realizes.cast
  apply Realizes.factor
  refine @Realizes.binary α σ V _ _ n m g s k pack t _ _ L W _ _ _ _
    (fun r : Fin (d+1) => Z r.val (P.edges L a k))
    (fun r => G r.val (Nat.le_of_lt_succ r.isLt) (P.edges L a k)) _ ?eq _ _
    (Equiv.refl _) (Nat.succ_pos d) ((Nat.succ_le_succ hd).trans (binarySize_ge _))
    (P.ctrl i) h

end Run
end Pattern
end CoulombDynamics.Leaf
