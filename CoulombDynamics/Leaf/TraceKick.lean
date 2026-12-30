module

public import CoulombDynamics.Leaf.Flux

/-!
# A shell trace in terms of integer slot ranks

The normalization of a single shell cancels the weight of the
capacity padding. The quotient of the incoming slot by the address
count is retained on the reverse address.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Frame CoulombDynamics.Model Slots

namespace Kick

variable {n m g r s k : ℕ} {α : Type*} [Fintype α] [Nonempty α]
  (d : Kick n) (p : Parameters) (c : Lattice → ℂ) (hc : ∀ v, ‖c v‖ ≤ weight p v)
  (κ w : ℝ) (hr : 0 < r) {u : ℝ} (hu : 0 < u)
  (hmass : Fintype.card α * (1 / (p.side * (r:ℝ)^2)) ≤ u)
  (ha : Fintype.card α ≤ capacity m) (e : α ≃ Fin k)
  (a : ∀ y : Config n m g, Addresses α (d.legal κ w r y))

theorem single_score (x : Config n m g) (v : Lattice) (hv : d.legal κ w r x v) :
    (d.singleShell p c hc κ w hr hu hmass a).score (x,(a x).pack v hv) =
      (Fintype.card α:ℂ) * c v := by
  let R := d.transfer κ w r a
  let f := fun (_ : Config n m g) v => ((Fintype.card α:ℝ) / u) • c v
  let hf := d.shell_amplitude (m:=m) (g:=g) p c hc κ w hr hu hmass
  change (u:ℂ) * (R.path f hf).amp (x,(R.address x).pack v hv) = _
  erw [R.amp_pack f hf x v hv]
  simp only [f,Complex.real_smul,Complex.ofReal_div,Complex.ofReal_natCast]
  have hu' : (u:ℂ) ≠ 0 := by exact_mod_cast hu.ne'
  field_simp

theorem single_reject (x : Config n m g) (i : α) (hi : ¬(a x).Accepted i) :
    (d.singleShell p c hc κ w hr hu hmass a).score (x,i) = 0 := by
  classical
  simp only [Scaled.score,singleShell,Transfer.path,transfer]
  erw [ite_eq_right hi,mul_zero]

theorem fixed_hit (x : Config n m g) (i j : Fin (capacity m))
    (v : Lattice) (hv : d.legal κ w r x v) (hf : fresh k (capacity m) i.val)
    (he : (e ((a x).pack v hv)).val = i.val % k)
    (hj : j.val = (e ((a (updated (d.delta v) x)).pack (-v) (d.reverse κ w r hv))).val +
      k * (i.val / k))
    {z : Polar} (hz : z.Models s 1 (c v)) :
    (d.fixedShell p c hc κ w hr hu hmass ha e a).Trace s 1 (x,i)
      (updated (d.delta v) x,j) (z.times (gain (capacity m) k)) := by
  have hk : Fintype.card α = k := (Fintype.card_congr e).trans (Fintype.card_fin _)
  have hk' : 0 < k := hk ▸ Fintype.card_pos
  have he' : e.symm (digit hk' i.val) = (a x).pack v hv := by
    apply e.injective
    rw [e.apply_symm_apply]
    exact Fin.ext he.symm
  constructor
  · unfold fixedShell
    rw [Scaled.score_balanced,ite_eq_left hf,he',single_score,hk,
      ← mul_assoc, ← Complex.ofReal_natCast,← Complex.ofReal_mul,
      div_mul_cancel₀ _ (by positivity : (k:ℝ) ≠ 0)]
    exact hz.times _
  · intro _
    unfold fixedShell
    rw [Scaled.forward_balanced _ _ _ _ _ _ hf,he']
    let R := d.transfer κ w r a
    change ((R.go (x,(R.address x).pack v hv)).1,
      (repeated e hk' (hk ▸ ha)).pack
        (((repeated e hk' (hk ▸ ha)).read i).1,(R.go (x,(R.address x).pack v hv)).2)) = _
    erw [R.go_pack x v hv]
    refine Prod.ext rfl (Fin.ext ?_)
    erw [replace_val _ _ _ i _ hf,hj]
    rfl

theorem fixed_reject (x : Config n m g) (i : Fin (capacity m)) (hk : 0 < k)
    (h : fresh k (capacity m) i.val → ¬(a x).Accepted (e.symm (digit hk i.val))) :
    (d.fixedShell p c hc κ w hr hu hmass ha e a).score (x,i) = 0 := by
  unfold fixedShell
  rw [Scaled.score_balanced]
  split
  next hf => rw [single_reject _ _ _ _ _ _ _ _ _ _ _ _ (h hf),mul_zero]
  · rfl

end Kick
end CoulombDynamics.Leaf
