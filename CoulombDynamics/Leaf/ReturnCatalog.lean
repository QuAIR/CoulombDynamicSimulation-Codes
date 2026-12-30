module

public import CoulombDynamics.Leaf.ReturnBlock
public import CoulombDynamics.Leaf.ReturnDraw
public import CoulombDynamics.Leaf.Stages

/-!
# Reversal for the physical stage families

The same address transformation works after restriction to active
records and the affine change of the clock.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Frame CoulombDynamics.Model

namespace Catalog

variable {n m g w W J f q : ℕ} {σ V : Type*} [Fintype σ] [DecidableEq σ] [DecidableEq V]
  (C : Catalog (Label n σ) V) (e : Fin W ↪ V)
  (p : Parameters) (S : Charges σ) {κ t : ℝ} (hm : 1 ≤ m)
  (hN : 1 ≤ recordCount n σ) (hW : f*W ≤ 8*recordCount n σ) (hw : W ≤ w)

theorem returns_bare (hq : 1 ≤ q) (κ t : ℝ) :
    (C.bare (g:=g) e p S hm hN hW hw hq κ t).Returns (toggleGroup id) := by
  classical
  unfold bare
  apply returns_groupBlock
  intro s hs
  apply Scaled.Returns.cast
  apply returns_bareBlock

variable (hκ : 4 ≤ κ * p.side^2) (hq : 32 ≤ q) (hJ : 1 ≤ J)
  (hc : Covers (energy κ : Config n m g → ℝ) (chosenScale (recordCount n σ) m J q) J)

theorem returns_rotation (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (C.rotation e p S hm hN hW hw hκ hq hJ hc ht).Returns (toggleGroup togglePaths) := by
  classical
  unfold rotation
  apply returns_groupBlock
  intro s hs
  apply Scaled.Returns.cast
  apply returns_rotationBlock

theorem returns_central (t : ℝ) :
    (C.central e p S hm hN hW hw hκ hq hJ hc t).Returns (toggleGroup togglePaths) := by
  classical
  unfold central
  apply returns_groupBlock
  intro s hs
  apply Scaled.Returns.cast
  apply returns_centralBlock

end Catalog

namespace Channel

variable {ι κ γ α : Type*} (e : ι ≃ κ × γ) (z : γ) [DecidableEq γ]

theorem Retraces.slice {K : Channel ι α} {r : α → α} (h : K.Retraces r) :
    (K.slice e z).Retraces r := by
  intro i u j v ha he
  simp only [Channel.slice,enter,leave] at ha he ⊢
  by_cases hp : (e (K.forward (e.symm (i,z),u)).1).2 = z
  · erw [ite_eq_left hp] at ha
    obtain ⟨hj,hv⟩ := Prod.mk.inj he
    have hy : (K.forward (e.symm (i,z),u)).1 = e.symm (j,z) := by
      rw [← Equiv.apply_eq_iff_eq e,Equiv.apply_symm_apply]
      exact Prod.ext hj hp
    obtain ⟨hg,hr⟩ := h _ _ _ _ ha (Prod.ext hy hv)
    erw [hr]
    simp [hg]
  · erw [ite_eq_right hp] at ha
    contradiction

end Channel

namespace Family

variable {ι κ γ α : Type*} [DecidableEq ι] [Fintype ι] [Fintype α]
  {A L T u δ : ℝ} {F : ℝ → Matrix ι ι ℂ} {P : Family ι α A L T F}
  {r : α → α}

def Returns (P : Family ι α A L T F) (r : α → α) :=
  ∀ t ht, (P.select t ht).Returns r

theorem Returns.retime (h : P.Returns r) (hi : Interval T u δ) (ha : δ*A ≤ 1/2) :
    (P.retime hi ha).Returns r := by
  intro t ht
  exact ((h _ (hi.mem ht)).factor δ).relax (mul_nonneg hi.span P.rate_nonneg)
    ha (by norm_num)

theorem Returns.slice [DecidableEq κ] [DecidableEq γ] [Fintype κ] [Fintype γ]
    (h : P.Returns r) (e : ι ≃ κ × γ) (z : γ) :
    (P.slice e z).Returns r :=
  fun t ht => Channel.Retraces.slice e z (h t ht)

end Family

namespace Rates

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 600000

def toggle (z : FinalTime.Stage) (m J q : ℕ) : Inner z m J q → Inner z m J q :=
  match z with
  | .bare => id
  | .rotation | .central => togglePaths

variable (z : FinalTime.Stage) {m q n g b f W w : ℕ} {p : Parameters} {T : ℝ}
  (r : ScalarSample p T b) (h : 0 < r.beta)
  {V : Type} [DecidableEq V] (C : Catalog (Label n r.Replica) V) (e : Fin W ↪ V)
  (hn : 1 ≤ n) (hm : 1 ≤ m) (hq : 32 ≤ q) (hW : f*W ≤ 8*r.records n) (hw : W ≤ w)

theorem returns_family :
    (family (g:=g) z r h C e hn hm hq hW hw).Returns
      (toggleGroup (toggle z m (bandsNeeded n m) q)) := by
  intro t ht
  cases z with
  | bare =>
    simp only [family,Catalog.bareFamily,toggle]
    apply Catalog.returns_bare
  | rotation =>
    simp only [family,Catalog.rotationFamily,toggle]
    apply Catalog.returns_rotation
  | central =>
    simp only [family,Catalog.centralFamily,toggle]
    apply Catalog.returns_central

end Rates
end CoulombDynamics.Leaf
