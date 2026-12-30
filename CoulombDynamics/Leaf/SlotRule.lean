module

public import CoulombDynamics.Leaf.SlotMath

/-!
# An arithmetic rule for the fixed-shell query

The rule computes a total candidate and a polar score. Equality with
the addressed path is required only on nonzero branches. The return
slot is reduced modulo capacity even on rejected inputs.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Frame CoulombDynamics.Model Slots

structure Answer (ι α : Type*) where
  data : ι
  address : α
  polar : Polar

namespace Answer

variable {ι α : Type*} [DecidableEq ι] [Fintype α] {a : ℝ} {X : Matrix ι ι ℂ}

def Describes (y : Answer ι α) (B : Scaled ι α a X) (s k : ℕ) (x : ι) (u : α) :=
  B.Trace s k (x,u) (y.data,y.address) y.polar

end Answer

namespace Kick

variable {n m g r s k : ℕ} {α : Type*} [Fintype α] [Nonempty α]

def slot (d : Kick n) (κ w : ℝ) (r k : ℕ)
    (read : Config n m g → ℕ → Lattice) (key : Config n m g → Lattice → ℕ)
    (z : Lattice → Polar) (x : Config n m g) (i : Fin (capacity m)) :
    Answer (Config n m g) (Fin (capacity m)) :=
  open Classical in
  let v := read x (i.val % k)
  let y := updated (d.delta v) x
  let j := key y (-v) + k*(i.val / k)
  let ok := fresh k (capacity m) i.val ∧ d.legal κ w r x v ∧ key x v = i.val % k
  ⟨y,digit (NeZero.pos _) j,if ok then (z v).times (gain (capacity m) k) else Polar.scalar 0⟩

variable (d : Kick n) (p : Parameters) (c : Lattice → ℂ) (hc : ∀ v, ‖c v‖ ≤ weight p v)
  (κ w : ℝ) (hr : 0 < r) {u : ℝ} (hu : 0 < u)
  (hmass : Fintype.card α * (1 / (p.side * (r:ℝ)^2)) ≤ u)
  (ha : Fintype.card α ≤ capacity m) (e : α ≃ Fin k)
  (a : ∀ y : Config n m g, Addresses α (d.legal κ w r y))

theorem slot_trace
    (read : Config n m g → ℕ → Lattice) (key : Config n m g → Lattice → ℕ)
    (hrd : ∀ x i, (a x).read (e.symm i) = read x i.val)
    (hkey : ∀ x v h, (e ((a x).pack v h)).val = key x v)
    (z : Lattice → Polar) (hz : ∀ v, (z v).Models s 1 (c v))
    (x : Config n m g) (i : Fin (capacity m)) :
    (d.slot κ w r k read key z x i).Describes
      (d.fixedShell p c hc κ w hr hu hmass ha e a) s 1 x i := by
  classical
  let v := read x (i.val % k)
  let y := updated (d.delta v) x
  have hk : Fintype.card α = k := (Fintype.card_congr e).trans (Fintype.card_fin _)
  have hk' : 0 < k := hk ▸ Fintype.card_pos
  have hcap : k ≤ capacity m := hk ▸ ha
  simp only [Answer.Describes,slot]
  split
  next h =>
    obtain ⟨hf,hv,he⟩ := h
    apply d.fixed_hit p c hc κ w hr hu hmass ha e a x i _ v hv hf
    · exact (hkey x v hv).trans he
    · have ht := d.reverse κ w r hv
      let q := (a y).pack (-v) ht
      let j := (repeated e hk' hcap).pack (((repeated e hk' hcap).read i).1,q)
      have hj : j.val = key y (-v) + k*(i.val / k) :=
        (replace_val _ _ _ i _ hf).trans (congrArg (· + k*(i.val / k)) (hkey y (-v) ht))
      change (key y (-v) + k*(i.val / k)) % capacity m = (e q).val + k*(i.val / k)
      rw [← hj,Nat.mod_eq_of_lt j.isLt]
      exact replace_val _ _ _ i _ hf
    · exact hz v
  next h =>
    apply Scaled.Trace.rejected
    apply d.fixed_reject p c hc κ w hr hu hmass ha e a x i hk'
    intro hf ha'
    apply h
    refine ⟨hf,?_⟩
    let j := digit hk' i.val
    have hh : (a x).read (e.symm j) = v := hrd x j
    obtain ⟨hv,he⟩ := ha'
    change d.legal κ w r x v ∧ key x v = i.val % k
    rw [← hh]
    refine ⟨hv,?_⟩
    rw [← hkey x _ hv,he,e.apply_symm_apply]
    rfl

end Kick
end CoulombDynamics.Leaf
