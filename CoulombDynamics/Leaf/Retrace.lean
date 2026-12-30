module

public import CoulombDynamics.Leaf.ScoreSelect
public import CoulombDynamics.Leaf.Sliced

/-!
# Retracing a successful path

Reversing all commutator choices and rerunning the forward rule recovers
the input on every nonzero branch. The reverse amplitude may have a
different phase but it is nonzero.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator


namespace Channel

variable {ι κ α β γ : Type*} {K : Channel ι α} {r : α → α}

def Retraces (K : Channel ι α) (r : α → α) : Prop :=
  ∀ i u j v, K.amp (i,u) ≠ 0 → K.forward (i,u) = (j,v) →
    K.amp (j,r v) ≠ 0 ∧ K.forward (j,r v) = (i,r u)

namespace Retraces

theorem zero (ι α : Type*) (r : α → α) : (Channel.zero ι α).Retraces r :=
  fun _ _ _ _ h => False.elim (h rfl)

theorem filter (h : K.Retraces r) {f : ι → ι → ℂ} {hf : ∀ i j, ‖f i j‖ ≤ 1}
    (hs : ∀ i j, f j i ≠ 0 → f i j ≠ 0) : (K.filter f hf).Retraces r := by
  intro i u j v ha he
  change K.forward (i,u) = (j,v) at he
  change f (K.forward (i,u)).1 i * K.amp (i,u) ≠ 0 at ha
  rw [he] at ha
  obtain ⟨hg,hr⟩ := h _ _ _ _ (right_ne_zero_of_mul ha) he
  refine ⟨?_,hr⟩
  change f (K.forward (j,r v)).1 j * K.amp (j,r v) ≠ 0
  rw [hr]
  exact mul_ne_zero (hs i j (left_ne_zero_of_mul ha)) hg

theorem scale (h : K.Retraces r) (z : ℂ) (hz : ‖z‖ ≤ 1) : (K.scale z hz).Retraces r :=
  h.filter (f:=fun _ _ => z) (hf:=fun _ _ => hz) (fun _ _ he => he)

theorem select {F : β → Channel ι α} (h : ∀ t, (F t).Retraces r) :
    (Channel.select F).Retraces (Prod.map id r) := by
  rintro i ⟨t,u⟩ j ⟨s,v⟩ ha he
  change (F t).amp (i,u) ≠ 0 at ha
  change (((F t).forward (i,u)).1,t,((F t).forward (i,u)).2) = (j,s,v) at he
  simp only [Prod.mk.injEq] at he
  obtain ⟨he,rfl,hv⟩ := he
  obtain ⟨hg,hr⟩ := h t _ _ _ _ ha (Prod.ext he hv)
  refine ⟨hg,?_⟩
  change (((F t).forward (j,r v)).1,t,((F t).forward (j,r v)).2) = (i,t,r u)
  rw [hr]

theorem unused (h : K.Retraces r) (f : β → β) :
    (Channel.select (fun _ : β => K)).Retraces (Prod.map f r) := by
  rintro i ⟨t,u⟩ j ⟨s,v⟩ ha he
  change K.amp (i,u) ≠ 0 at ha
  change ((K.forward (i,u)).1,t,(K.forward (i,u)).2) = (j,s,v) at he
  simp only [Prod.mk.injEq] at he
  obtain ⟨he,rfl,hv⟩ := he
  obtain ⟨hg,hr⟩ := h _ _ _ _ ha (Prod.ext he hv)
  refine ⟨hg,?_⟩
  change ((K.forward (j,r v)).1,f t,(K.forward (j,r v)).2) = (i,f t,r u)
  rw [hr]

theorem rename (h : K.Retraces r) (e : α ≃ β) (s : β → β)
    (he : ∀ u, e (r u) = s (e u)) : (K.rename e).Retraces s := by
  intro i u j v ha hf
  obtain ⟨u,rfl⟩ := e.surjective u
  obtain ⟨v,rfl⟩ := e.surjective v
  have hm (x : ι) (a : α) :
      (K.rename e).forward (x,e a) =
      (Equiv.prodCongr (Equiv.refl ι) e) (K.forward (x,a)) := by simp [Channel.rename]
  have hs (x : ι) (a : α) : (K.rename e).amp (x,e a) = K.amp (x,a) := by simp [Channel.rename]
  rw [hs] at ha
  rw [hm] at hf
  obtain ⟨hg,hr⟩ := h _ _ j v ha ((Equiv.prodCongr (Equiv.refl ι) e).injective hf)
  rw [← he, ← he, hs, hm, hr]
  exact ⟨hg,rfl⟩

theorem pad [DecidableEq β] (h : K.Retraces r) (d : Slots α β) (s : β → β)
    (he : ∀ u, d.pack (r u) = s (d.pack u)) : (K.pad d).Retraces s := by
  intro i u j v ha hf
  change (if d.pack (d.read u) = u then K.amp (i,d.read u) else 0) ≠ 0 at ha
  split at ha
  next hu =>
    change ((K.forward (i,d.read u)).1,d.pack (K.forward (i,d.read u)).2) = (j,v) at hf
    let y := (K.forward (i,d.read u)).2
    have hj := (Prod.mk.inj hf).1
    have hv : d.pack y = v := (Prod.mk.inj hf).2
    obtain ⟨hg,hr⟩ := h _ _ j y ha (Prod.ext hj rfl)
    rw [← hv, ← he, ← hu]
    simp only [Channel.pad,d.read_pack,ite_true,hr,hg,ne_eq,not_false_eq_true,true_and]
    rw [he]
  · contradiction

end Retraces
end Channel
end CoulombDynamics.Leaf
