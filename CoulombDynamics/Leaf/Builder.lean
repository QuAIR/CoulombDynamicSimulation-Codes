module

public import CoulombDynamics.Leaf.Formula

/-!
# Composition of cache-walk implementations

The cost bounds both the number of updates and the weight of any
one expression. Masking a walk by a static predicate adds the cost
of the mask without unrolling data-dependent branches.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator

open CoulombDynamics.Model CoulombDynamics.Frame
open scoped Classical


open CoulombDynamics.Leaf.Expr CoulombDynamics.Leaf.Formula
namespace Walk

variable {X : Type*} {I : Type} {E : X → I → ℤ} {a b d j m q : ℕ}
  {U W : X → Walk m (Position q)} {A : X → Prop} {p : X → Polar} {v : X → ℝ}

def Builds (E : X → I → ℤ) (a b : ℕ) (U : X → Walk m (Position q)) :=
  { c : Script I (Register q) // Script.Fits c b b ∧ ∀ x k, Performs k a (E x) c (U x) }

namespace Builds

def mono (h : Builds E a b U) (hb : b ≤ d) : Builds E a d U := by
  obtain ⟨c,hc,g⟩ := h
  exact ⟨c,hc.mono hb hb,g⟩

def congr (h : Builds E a b U) (he : ∀ x, U x = W x) : Builds E a b W :=
  funext he ▸ h

def follow (h : Builds E a b U) (g : Builds E a d W) :
    Builds E a (b+d) (fun x => (U x).follow (W x)) := by
  obtain ⟨c,hc,h⟩ := h
  obtain ⟨z,hz,g⟩ := g
  exact ⟨c++z,(hc.mono le_rfl (Nat.le_add_right b d)).append
    (hz.mono le_rfl (Nat.le_add_left d b)),fun x k => (h x k).follow (g x k)⟩

def skip (E : X → I → ℤ) (a : ℕ) :
    Builds E a 0 (fun _ => Walk.skip (m:=m) (q:=q)) :=
  ⟨[],Script.Fits.empty,fun _ _ => Performs.skip⟩

def guard (h : Builds E a b U) (g : Flag E d A) :
    Builds E a (b+12*d+18) (fun x => if A x then U x else Walk.skip) := by
  obtain ⟨c,hc,h⟩ := h
  obtain ⟨z,hz,g⟩ := g
  refine ⟨Script.guard z c,(hc.guard z).mono (by omega) (by omega),?_⟩
  intro x k
  dsimp only
  split
  next he => exact (h x k).guard ((g x).mpr he)
  next he => exact Performs.off _ (mt (g x).mp he)

def branch (h : Builds E a b U) (g : Builds E a d W) (f : Flag E j A) :
    Builds E a (b+d+24*j+84) (fun x => if A x then U x else W x) := by
  apply ((h.guard f).follow (g.guard f.not)).mono (by omega) |>.congr
  intro x
  by_cases hx : A x <;> simp [hx]

end Builds

def emitStep (q : ℕ) (p : PolarExpr I) : Update I (Register q) where
  write i := var (.inr i)
  factor := p.plug (fun j => var (.inl j))

def Builds.emit (hp : Weight E b p) :
    Builds E a (2*b+1) (fun x => Walk.emit (m:=m) (q:=q) (p x)) := by
  obtain ⟨v,hv,hp⟩ := hp
  have hc : (emitStep q v).Bounded (2*b+1) := by
    constructor
    · intro j
      exact Nat.succ_le_succ (Nat.zero_le _)
    · exact (PolarExpr.width_plug _ _ (t:=1) (fun _ => le_rfl)).trans
        ((Nat.mul_le_mul_left 2 hv).trans (Nat.le_succ _))
  refine ⟨[emitStep q v],(Script.Fits.one hc).mono (by omega) le_rfl,?_⟩
  intro x k hl y r z hy hz
  refine ⟨z,hy,hz,fun _ _ => rfl,?_⟩
  have hr := Script.Run.one (σ:=E x) (u:=emitStep q v) (hy.store_small hl r hz)
    (hy.store_small hl r hz)
  have hs : (emitStep q v).value (E x) (store y r z) = p x := by
    simp only [Update.value,emitStep,PolarExpr.read_plug,eval_var,Sum.elim_inl,hp]
  rw [hs] at hr
  exact hr

def Builds.times (h : Builds E a b U) (g : Scalar E d v) :
    Builds E a (b+2*d+9) (fun x => (U x).times (v x)) := by
  refine ((h.follow (Builds.emit g.weight)).mono (by omega)).congr ?_
  exact fun _ => (times_eq _ _).symm

end Walk
end CoulombDynamics.Leaf
