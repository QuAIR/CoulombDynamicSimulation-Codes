module

public import CoulombDynamics.Leaf.ReturnPath

/-!
# Commutator addresses reverse by toggling the direction bit

The product visits each endpoint in the opposite order on its return.
Both child addresses keep their original positions in the register.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Execution

namespace Scaled

variable {ι α β : Type*} [DecidableEq ι] [Fintype α] [Fintype β] [Fintype ι]
  {a b : ℝ} {X Y : Matrix ι ι ℂ}
  {B : Scaled ι α a X} {C : Scaled ι β b Y} {f : α → α} {g : β → β}

def togglePair (f : α → α) (g : β → β) : Fin 2 × α × β → Fin 2 × α × β :=
  Prod.map flipBit (Prod.map f g)

theorem forward_bracket (B : Scaled ι α a X) (C : Scaled ι β b Y)
    (i : ι) (d : Fin 2) (u : α) (v : β) :
    (B.bracket C).path.forward (i,d,u,v) =
      if d = 0 then
        let y := C.path.forward (i,v)
        let z := B.path.forward (y.1,u)
        (z.1,d,z.2,y.2)
      else
        let y := B.path.forward (i,u)
        let z := C.path.forward (y.1,v)
        (z.1,d,y.2,z.2) := by
  fin_cases d <;> rfl

theorem Returns.bracket (h : B.Returns f) (k : C.Returns g) :
    (B.bracket C).Returns (togglePair f g) := by
  rintro i ⟨d,u,v⟩ j ⟨d',u',v'⟩ ha he
  fin_cases d
  · change B.path.amp ((C.path.forward (i,v)).1,u) * C.path.amp (i,v) ≠ 0 at ha
    change (B.bracket C).path.forward (i,0,u,v) = _ at he
    rw [forward_bracket,ite_eq_left rfl] at he
    simp only [Prod.mk.injEq] at he
    obtain ⟨hj,rfl,hu,hv⟩ := he
    obtain ⟨hb,hr⟩ := h _ _ _ _ (left_ne_zero_of_mul ha) (Prod.ext hj hu)
    obtain ⟨hc,hs⟩ := k _ _ (C.path.forward (i,v)).1 v' (right_ne_zero_of_mul ha) (Prod.ext rfl hv)
    change (B.bracket C).path.amp (j,1,f u',g v') ≠ 0 ∧
      (B.bracket C).path.forward (j,1,f u',g v') = (i,1,f u,g v)
    constructor
    · change (-1 : ℂ) * (C.path.amp ((B.path.forward (j,f u')).1,g v') *
        B.path.amp (j,f u')) ≠ 0
      rw [hr]
      exact mul_ne_zero (by simp) (mul_ne_zero hc hb)
    · rw [forward_bracket,ite_eq_right one_ne_zero]
      dsimp only
      rw [hr,hs]
  · change (-1:ℂ) * (C.path.amp ((B.path.forward (i,u)).1,v) *
      B.path.amp (i,u)) ≠ 0 at ha
    have ha' := right_ne_zero_of_mul ha
    change (B.bracket C).path.forward (i,1,u,v) = _ at he
    rw [forward_bracket,ite_eq_right one_ne_zero] at he
    simp only [Prod.mk.injEq] at he
    obtain ⟨hj,rfl,hu,hv⟩ := he
    obtain ⟨hc,hs⟩ := k _ _ _ _ (left_ne_zero_of_mul ha') (Prod.ext hj hv)
    obtain ⟨hb,hr⟩ := h _ _ (B.path.forward (i,u)).1 u' (right_ne_zero_of_mul ha') (Prod.ext rfl hu)
    change (B.bracket C).path.amp (j,0,f u',g v') ≠ 0 ∧
      (B.bracket C).path.forward (j,0,f u',g v') = (i,0,f u,g v)
    constructor
    · change B.path.amp ((C.path.forward (j,g v')).1,f u') * C.path.amp (j,g v') ≠ 0
      rw [hs]
      exact mul_ne_zero hb hc
    · rw [forward_bracket,ite_eq_left rfl]
      dsimp only
      rw [hs,hr]

end Scaled
end CoulombDynamics.Leaf
