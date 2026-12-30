module

public import CoulombDynamics.Leaf.Retrace

/-!
# Reverse address rules for scaled channels

Unused directions may be toggled freely. Binary selectors preserve their
choice and copy digits, and energy tests are symmetric.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Frame

namespace Scaled

variable {ι α β : Type*} [DecidableEq ι] [Fintype α] [Fintype β]
  {a b r s : ℝ} {X Y : Matrix ι ι ℂ} {E : ι → ℝ}
  {B : Scaled ι α a X} {f : α → α}

def Returns (B : Scaled ι α a X) (f : α → α) : Prop := B.path.Retraces f

namespace Returns

theorem zero (ι α : Type*) [DecidableEq ι] [Fintype α] (a : ℝ) (f : α → α) :
    (Scaled.zero ι α a).Returns f := Channel.Retraces.zero _ _ f

theorem cast (h : B.Returns f) (ha : a = b) (hX : X = Y) :
    (B.cast ha hX).Returns f := h

theorem rename (h : B.Returns f) (e : α ≃ β) (g : β → β)
    (he : ∀ u, e (f u) = g (e u)) :
    (B.rename e).Returns g := Channel.Retraces.rename h e g he

theorem unused [Nonempty β] (h : B.Returns f) (g : β → β) :
    (B.unused β).Returns (Prod.map g f) := Channel.Retraces.unused h g

theorem relax (h : B.Returns f) (ha : 0 ≤ a) (hab : a ≤ b) (hb : 0 < b) :
    (B.relax ha hab hb).Returns f := Channel.Retraces.scale h _ (by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact (div_le_one hb).mpr hab)

theorem factor (h : B.Returns f) (t : ℝ) : (B.factor t).Returns f := h

theorem attenuate (h : B.Returns f) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    (B.attenuate z hz).Returns f := Channel.Retraces.scale h z hz

theorem neg (h : B.Returns f) : B.neg.Returns f := h.attenuate _ (by simp)

theorem filter (h : B.Returns f) (g : ι → ι → ℂ) (hg : ∀ i j, ‖g i j‖ ≤ 1)
    (hs : ∀ i j, g j i ≠ 0 → g i j ≠ 0) :
    (B.filter g hg).Returns f := Channel.Retraces.filter (hf:=hg) h hs

theorem pass (h : B.Returns f) (E : ι → ℝ) (r : ℝ) :
    (B.pass E r).Returns f := by
  unfold Scaled.pass
  apply cast
  apply h.filter
  intro i j
  rw [abs_sub_comm]
  exact id

theorem shrink {B : Scaled ι α a (Frame.pass E s X)} (h : B.Returns f) (hr : r ≤ s) :
    (B.shrink hr).Returns f := h.pass E r

theorem lowShrink {B : Scaled ι α a (Frame.low E s X)} (h : B.Returns f) (hr : r ≤ s^2) :
    (B.lowShrink hr).Returns f := h.pass E r

theorem band {B : Scaled ι α a (Frame.pass E (2*r) X)} (h : B.Returns f) (hr : 0 < r) :
    (B.band hr).Returns f := by
  unfold Scaled.band
  apply cast
  apply factor
  apply h.filter
  intro i j
  have hm : signedRatio E r i j = -signedRatio E r j i := by
    rw [signedRatio,signedRatio,abs_sub_comm]
    split
    · rw [← neg_sub (E i) (E j),Complex.ofReal_neg,div_neg,neg_neg]
    · simp
  rw [hm,neg_ne_zero]
  exact id

theorem copies_norm {n P : ℕ} (hn : 0 < n) (hp : n ≤ P) :
    ‖(↑((P:ℝ)/(2*(((P/n:ℕ):ℝ)*n))) : ℂ)‖ ≤ 1 := by
  have hc := Slots.copies_pos hn hp
  rw [Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  apply (div_le_one (by positivity)).mpr
  exact_mod_cast Slots.copies_half hn hp

theorem balanced {n P : ℕ} (h : B.Returns id) (e : α ≃ Fin n) (hn : 0 < n) (hp : n ≤ P) :
    (B.balanced e hn hp).Returns id := by
  unfold Scaled.balanced Returns Channel.balanced
  apply Channel.Retraces.scale _ _ (copies_norm hn hp)
  exact (Channel.Retraces.unused h id).pad (Slots.repeated e hn hp) id (fun _ => rfl)

variable {Z : β → Matrix ι ι ℂ} [Nonempty β] {F : ∀ i, Scaled ι α a (Z i)}

theorem select (h : ∀ i, (F i).Returns f) :
    (Scaled.select F).Returns (Prod.map id f) :=
  Channel.Retraces.select (F:=fun i => (F i).path) h

theorem binarySelect [DecidableEq α] [Nonempty α] (h : ∀ i, (F i).Returns f)
    {n P : ℕ} (e : β ≃ Fin n) (hn : 0 < n) (hp : n ≤ P) :
    (Scaled.binarySelect F e hn hp).Returns (Prod.map id f) := by
  unfold Scaled.binarySelect Returns
  apply Channel.Retraces.scale _ _ (copies_norm hn hp)
  apply Channel.Retraces.pad (Channel.Retraces.unused (select h) id)
  intro u
  rfl

end Returns
end Scaled
end CoulombDynamics.Leaf
