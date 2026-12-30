module

public import CoulombDynamics.Leaf.ReturnPath
public import CoulombDynamics.Leaf.Collision

/-!
# Reverse transfers in signed shells

The legal address contains its own return address even when the sampled
amplitude has a phase. Negating the transfer preserves its magnitude.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Frame CoulombDynamics.Model

namespace Transfer

variable {ι α : Type*} (R : Transfer ι α)
    (f : ι → Lattice → ℂ) (hf : ∀ i v, R.legal i v → ‖f i v‖ ≤ 1)

theorem amp_pack (i : ι) (v : Lattice) (hv : R.legal i v) :
    (R.path f hf).amp (i, (R.address i).pack v hv) = f i v := by
  simp only [path, Addresses.accepted_pack, ite_true, Addresses.read_pack]

theorem returns (hs : ∀ i v, R.legal i v → f i v ≠ 0 → f (R.next i v) (-v) ≠ 0) :
    (R.path f hf).Retraces id := by
  classical
  intro i a j b ha he
  have hp : (R.address i).Accepted a := by
    by_contra h
    exact ha (by simp [path,h])
  have hr := R.involutive i a hp
  change R.go (i,a) = (j,b) at he
  rw [he] at hr
  refine ⟨?_,hr⟩
  obtain ⟨v,hv,rfl⟩ : ∃ v, ∃ hv : R.legal i v, a = (R.address i).pack v hv :=
    ⟨_, hp.choose, hp.choose_spec.symm⟩
  rw [R.go_pack] at he
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
  rw [id_eq,amp_pack]
  rw [amp_pack] at ha
  exact hs i v hv ha

end Transfer

namespace Kick

variable {n m g r : ℕ} (d : Kick n) (p : Parameters)
  (c : Lattice → ℂ) (hc : ∀ v, ‖c v‖ ≤ weight p v) (hs : ∀ v, c v ≠ 0 → c (-v) ≠ 0)
  (κ w : ℝ) {α : Type*} [Fintype α] [Nonempty α]
  (hr : 0 < r) {u : ℝ} (hu : 0 < u)
  (hmass : Fintype.card α * (1 / (p.side * (r:ℝ)^2)) ≤ u)

include hs in
theorem returns_singleShell (a : ∀ y : Config n m g, Addresses α (d.legal κ w r y)) :
    (d.singleShell p c hc κ w hr hu hmass a).Returns id := by
  unfold singleShell Scaled.Returns
  refine Transfer.returns (d.transfer κ w r a) (fun _ v => ((Fintype.card α:ℝ)/u) • c v)
    (d.shell_amplitude (m:=m) (g:=g) p c hc κ w hr hu hmass) ?_
  intro i v _ h
  simp only [Complex.real_smul] at h ⊢
  exact mul_ne_zero (left_ne_zero_of_mul h) (hs v (right_ne_zero_of_mul h))

include hs in
theorem returns_fixedShell (ha : Fintype.card α ≤ capacity m) {k : ℕ} (e : α ≃ Fin k)
    (a : ∀ y : Config n m g, Addresses α (d.legal κ w r y)) :
    (d.fixedShell p c hc κ w hr hu hmass ha e a).Returns id := by
  unfold fixedShell
  exact (d.returns_singleShell p c hc hs κ w hr hu hmass a).balanced _ _ _

include hs in
theorem returns_windowShell (hr' : r ≤ 2*m) (hw : 1 ≤ w)
    (u : Config n m g → Lattice) (hu : d.CoversWindow (r:=r) p κ w u) :
    (d.windowShell p c hc κ w hr hr' hw u hu).Returns id := by
  let : NeZero (4*r) := ⟨by omega⟩
  let : NeZero (offsetCount r ((p.side*w)^2)) := ⟨Nat.succ_ne_zero _⟩
  simp only [windowShell]
  split <;> apply d.returns_fixedShell p c hc hs

include hs in
theorem returns_bareShell (hr' : r ≤ 2*m) :
    (d.bareShell (g:=g) p c hc hr hr').Returns id := by
  let : NeZero (4*r) := ⟨by omega⟩
  unfold bareShell
  apply Scaled.Returns.cast
  apply d.returns_fixedShell p c hc hs

include hs in
theorem returns_filtered (hm : 1 ≤ m) (hw : 1 ≤ w) (u : Config n m g → Lattice)
    (hu : ∀ r, d.CoversWindow (r:=r) p κ w u) :
    (d.filtered p c hc κ w hm hw u hu).Returns id := by
  let : NeZero (shellCount (2*m)) := ⟨(shellCount_pos _).ne'⟩
  unfold filtered
  apply Scaled.Returns.cast
  exact Scaled.Returns.binarySelect (f:=id) (fun _ => d.returns_windowShell p c hc hs _ _ _ _ _ _ _) _ _ _

include hs in
theorem returns_bare (hm : 1 ≤ m) :
    (d.bare (g:=g) p c hc hm).Returns id := by
  let : NeZero (shellCount (2*m)) := ⟨(shellCount_pos _).ne'⟩
  unfold bare
  apply Scaled.Returns.cast
  exact Scaled.Returns.binarySelect (f:=id) (fun _ => d.returns_bareShell p c hc hs _ _) _ _ _

end Kick
end CoulombDynamics.Leaf
