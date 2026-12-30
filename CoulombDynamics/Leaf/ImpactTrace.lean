module

public import CoulombDynamics.Leaf.Impact

/-!
# Agreement of the local rule with the physical shell path

A nonzero path must pass both whole-copy tests, the kinematic test,
and the canonical address test. Its return register is computed from
the two endpoints alone.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Frame CoulombDynamics.Model Slots

variable {n m g s : ℕ}

namespace Answer

variable {ι α : Type*} [DecidableEq ι] [Fintype α]
  {X Y : Matrix ι ι ℂ} {a b : ℝ} {k : ℕ} {B : Scaled ι α a X} {x : ι} {i : α}
  {u v : Answer ι α}

theorem Describes.replace (h : u.Describes B s k x i) (hs : 8 ≤ s)
    (hz : v.polar.scale = 0) (hu : u.polar.scale = 0) :
    v.Describes B s k x i := by
  have hh := (h.models.scale_eq_zero hs).mp hu
  refine ⟨?_,fun hn => False.elim (hn hh)⟩
  rw [hh]
  exact (Polar.Models.zero_iff _).mpr hz

theorem Describes.cast (h : u.Describes B s k x i) (ha : a = b) (hX : X = Y) :
    u.Describes (B.cast ha hX) s k x i := Scaled.Trace.cast h ha hX

end Answer

namespace Geometry

variable {x : Config n m g} {d : Kick n} {a : Geometry} {u : Config n m g → Lattice}
    {κ w B : ℝ} {filtering : Bool} {z : Lattice → Polar} {t : TransferCoins m}
    {A : ℝ} {X : Op n m g} {P : Scaled (Config n m g) (TransferCoins m) A X}

theorem impact_trace (hs : 8 ≤ s)
    (h : (d.solve κ w B filtering u z x t).Describes P s 1 x t)
    (h₀ : u x = a.axis)
    (h₁ : ∀ r v, a.test m r κ w v ↔ d.legal κ w r x v)
    (h₂ : ∀ v y, Moves (d.delta v) y x → u y = relativeOut a.axis v) :
    ((a.impact κ w B filtering z t).answer d x t).Describes P s 1 x t := by
  classical
  let v := a.transfer B filtering t
  let k := count B filtering t
  let r := radius t
  let J := shellCount (2*m)
  let key := SlotMath.encode (narrow B filtering t) r B
  let y := updated (d.delta v) x
  have he : d.solve κ w B filtering u z x t =
      ⟨y,(t.1,digit (NeZero.pos _) (key (u y) (-v) + k * (t.2.val / k))),
        if fresh J (binarySize J) t.1.val then
          (if fresh k (capacity m) t.2.val ∧ d.legal κ w r x v ∧ key a.axis v = t.2.val % k
          then (z v).times (gain (capacity m) k) else Polar.scalar 0).times (gain (binarySize J) J)
        else Polar.scalar 0⟩ := by
    simp only [Kick.solve,Kick.shell,Kick.slot,h₀]
    rfl
  rw [he] at h
  have he' : a.valid κ w B filtering t ↔ fresh J (binarySize J) t.1.val ∧
      fresh k (capacity m) t.2.val ∧ d.legal κ w r x v ∧ key a.axis v = t.2.val % k := by
    unfold valid
    simp only [h₁]
    rfl
  unfold impact
  split
  next hh =>
    obtain ⟨hf,hg⟩ := he'.mp hh
    have hy := h₂ v y hg.2.1.2.2.2.1
    rw [ite_eq_left hf,ite_eq_left hg,hy] at h
    exact h
  next hh =>
    apply h.replace hs rfl
    by_cases hf : fresh J (binarySize J) t.1.val
    · have hg : ¬(fresh k (capacity m) t.2.val ∧ d.legal κ w r x v ∧
          key a.axis v = t.2.val % k) := fun hh' => hh (he'.mpr ⟨hf,hh'⟩)
      rw [ite_eq_left hf,ite_eq_right hg]
      exact mul_zero _
    · rw [ite_eq_right hf]
      rfl

end Geometry
end CoulombDynamics.Leaf
