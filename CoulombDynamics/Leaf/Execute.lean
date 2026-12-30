module

public import CoulombDynamics.Leaf.Register

/-!
# Implementation relation for cache walks

An implementation restores every snapshot below its stack base.
Independent walks may therefore reuse the remaining slots. The
fixed word bound applies also on rejected invocations.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator

open CoulombDynamics.Model CoulombDynamics.Frame
open scoped Classical


open CoulombDynamics.Leaf.Expr
namespace Walk
variable {I : Type} {m q k a b : ℕ}
  {σ : I → ℤ} {c d : Script I (Register q)} {U W : Walk m (Position q)}
  {x : Position q → Lattice} {r : Reel m} {z : Memo q}

def Keeps (a : ℕ) (z y : Memo q) := ∀ i : Mark q, i.val < a → y i = z i

def Performs (k a : ℕ) (σ : I → ℤ) (c : Script I (Register q)) (W : Walk m (Position q)) :=
  limit m q ≤ 2^k → ∀ x r z, Legal m x → Small k z →
    let y := W x r
    ∃ z' : Memo q, Legal m y.data ∧ Small k z' ∧ Keeps a z z' ∧
      Script.Run k σ c (store x r z) (store y.data y.address z') y.polar

def follow (U W : Walk m (Position q)) : Walk m (Position q) := fun x r =>
  let l := U x r
  let y := W l.data l.address
  { y with polar := l.polar.combine y.polar }

def emit (p : Polar) : Walk m (Position q) := fun x r => ⟨x,r,p⟩
def skip : Walk m (Position q) := emit (Polar.scalar 1)

@[simp] theorem follow_skip (U : Walk m (Position q)) : U.follow skip = U := by
  funext x r
  simp [follow,skip,emit]

@[simp] theorem skip_follow (U : Walk m (Position q)) : follow skip U = U := by
  funext x r
  simp [follow,skip,emit]

theorem times_eq (U : Walk m (Position q)) (v : ℝ) :
    U.times v = U.follow (emit (Polar.scalar v)) := by
  funext x r
  simp [follow,times,adjust,emit,Polar.times,Polar.combine_comm]

theorem bracket_eq (U W : Walk m (Position q)) (d : Fin 2) :
    U.bracket W d = if d = 0 then (W.follow U).times 2 else (U.follow W).times (-2) := by
  funext x r
  by_cases hd : d = 0 <;> simp [hd,bracket,follow,times,adjust,Polar.combine_comm]

namespace Performs

theorem weaken (h : Performs k a σ c W) (hb : b ≤ a) : Performs k b σ c W := by
  intro hl x r z hx hz
  obtain ⟨y,hy,hu,ha,hr⟩ := h hl x r z hx hz
  exact ⟨y,hy,hu,fun _ hi => ha _ (hi.trans_le hb),hr⟩

theorem follow (h : Performs k a σ c U) (g : Performs k a σ d W) :
    Performs k a σ (c++d) (U.follow W) := by
  intro hl x r z hx hz
  obtain ⟨y,hy,hu,ha,hr⟩ := h hl x r z hx hz
  obtain ⟨t,ht,hv,hb,hs⟩ := g hl _ _ y hy hu
  exact ⟨t,ht,hv,fun i hi => (hb i hi).trans (ha i hi),hr.append hs⟩

theorem skip : Performs k a σ [] (Walk.skip (m:=m) (q:=q)) := by
  intro hl x r z hx hz
  exact ⟨z,hx,hz,fun _ _ => rfl,.nil (hx.store_small hl r hz)⟩

theorem guard {d : Condition I} (h : Performs k a σ c U) (hd : d.holds σ) :
    Performs k a σ (Script.guard d c) U := by
  intro hl x r z hx hz
  obtain ⟨y,hy,hu,ha,hr⟩ := h hl x r z hx hz
  exact ⟨y,hy,hu,ha,hr.guard hd⟩

theorem off {d : Condition I} (c : Script I (Register q)) (hd : ¬d.holds σ) :
    Performs k a σ (Script.guard d c) (Walk.skip (m:=m)) := by
  intro hl x r z hx hz
  exact ⟨z,hx,hz,fun _ _ => rfl,Script.off c (hx.store_small hl r hz) hd⟩

end Performs
end Walk
end CoulombDynamics.Leaf
