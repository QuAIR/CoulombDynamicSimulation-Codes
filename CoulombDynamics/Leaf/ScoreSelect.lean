module

public import CoulombDynamics.Leaf.Score
public import CoulombDynamics.Leaf.Repeats

/-!
# Scores of padded selectors

The same integer copy count enters both the branch test and the
normalization. The copy register is not changed by a successful call.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator


open Slots

def gain (P n : ℕ) : ℝ := P / ((P/n : ℕ) : ℝ)

namespace Scaled

variable {ι α β : Type*} [DecidableEq ι] [Fintype α] [Fintype β]
  {X : Matrix ι ι ℂ} {a : ℝ} {n P : ℕ}

theorem score_balanced (B : Scaled ι α a X) (e : α ≃ Fin n) (hn : 0 < n) (h : n ≤ P)
    (x : ι) (i : Fin P) :
    (B.balanced e hn h).score (x,i) =
      if fresh n P i.val then (↑(gain P n / n) : ℂ) * B.score (x,e.symm (digit hn i.val))
      else 0 := by
  let d := repeated e hn h
  change ((2*a:ℝ):ℂ) * ((↑((P:ℝ)/(2*(((P/n:ℕ):ℝ)*n))) : ℂ) *
    (if d.pack (d.read i) = i then B.path.amp (x,(d.read i).2) else 0)) = _
  by_cases hi : fresh n P i.val
  · rw [ite_eq_left ((valid_iff _ _ _ _).mpr hi), ite_eq_left hi, read_snd _ _ _ _ hi,
      score,gain]
    push_cast
    ring
  · rw [ite_eq_right (mt (valid_iff _ _ _ _).mp hi), ite_eq_right hi, mul_zero, mul_zero]

theorem forward_balanced (B : Scaled ι α a X) (e : α ≃ Fin n) (hn : 0 < n) (h : n ≤ P)
    (x : ι) (i : Fin P) (hi : fresh n P i.val) :
    (B.balanced e hn h).path.forward (x,i) =
      let y := B.path.forward (x,e.symm (digit hn i.val))
      (y.1,(repeated e hn h).pack (((repeated e hn h).read i).1,y.2)) := by
  rw [← read_snd e hn h i hi]
  rfl

variable [Nonempty β] {Z : β → Matrix ι ι ℂ} (F : ∀ i, Scaled ι α a (Z i))

theorem score_select (x : ι) (j : β) (v : α) :
    (select F).score (x,j,v) = (Fintype.card β:ℂ) * (F j).score (x,v) := by
  rw [score,Complex.ofReal_mul,Complex.ofReal_natCast,mul_assoc]
  rfl

variable [Nonempty α] [DecidableEq α]
  (e : β ≃ Fin n) (hn : 0 < n) (h : n ≤ P)

theorem score_binary (x : ι) (i : Fin P) (v : α) :
    (binarySelect F e hn h).score (x,i,v) =
      if fresh n P i.val then (gain P n:ℂ) * (F (e.symm (digit hn i.val))).score (x,v)
      else 0 := by
  let d := repeated e hn h
  change ((2*(n*a):ℝ):ℂ) * ((↑((P:ℝ)/(2*(((P/n:ℕ):ℝ)*n))) : ℂ) *
    (if (d.pack (d.read i),v) = (i,v) then
       (F (d.read i).2).path.amp (x,v) else 0)) = _
  have he : (d.pack (d.read i),v) = (i,v) ↔ fresh n P i.val := by
    simp only [Prod.mk.injEq,eq_self,and_true]
    exact valid_iff _ _ _ _
  by_cases hi : fresh n P i.val
  · erw [ite_eq_left (he.mpr hi), ite_eq_left hi, read_snd _ _ _ _ hi,score,gain]
    push_cast
    have hn' : (n:ℂ) ≠ 0 := by positivity
    field_simp
  · erw [ite_eq_right (mt he.mp hi), ite_eq_right hi, mul_zero, mul_zero]

theorem forward_binary (x : ι) (i : Fin P) (v : α) (hi : fresh n P i.val) :
    (binarySelect F e hn h).path.forward (x,i,v) =
      let y := (F (e.symm (digit hn i.val))).path.forward (x,v)
      (y.1,i,y.2) := by
  let d := repeated e hn h
  let y := (F (d.read i).2).path.forward (x,v)
  change (y.1, d.pack (d.read i), y.2) = _
  rw [← read_snd e hn h i hi, (valid_iff e hn h i).mpr hi]

end Scaled
end CoulombDynamics.Leaf
