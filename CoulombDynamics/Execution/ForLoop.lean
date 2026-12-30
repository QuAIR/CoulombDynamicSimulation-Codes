module

public import CoulombDynamics.Execution.Scheduled

/-!
# Contiguous iterations using a counter of bounded width
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Execution

open Model Matrix

variable {n m g w d R l r : ℕ} {G ε : ℝ} {S : (Config n m g → ℂ) → Prop}

namespace Scheduled

/-- Choose one list for each subinterval. The flat loop and the
inductive proof below use the same list in the same chronological order. -/
theorem sequence (U V : ℕ → Op n m g) (h₀ : U 0 = 1)
    (hu : ∀ i < R, U i ∈ unitaryGroup _ ℂ)
    (hs : ∀ i < R, ∀ ψ, S ψ → S (U i *ᵥ ψ))
    (hv : ∀ i < R, V i * U i = U (i+1))
    (hp : ∀ i < R, Scheduled S (V i) ε w G d l r) :
    ∃ p : Fin R → DataProgram n m g w,
      (∀ i, Program.Printable r (p i)) ∧ (∀ i, Nonempty (Uniform.Walk l r r (p i))) ∧
      Clean (legal n m g (Fin w)) S ((List.finRange R).flatMap p) (U R) (R*ε) ∧
      (((List.finRange R).flatMap p).length:ℝ) ≤ R*G ∧
      RunsIn ((List.finRange R).flatMap p) (R*d) := by
  choose p hp' using fun i : Fin R => hp i.val i.isLt
  let a (i : ℕ) : DataProgram n m g w := if hi : i < R then p ⟨i,hi⟩ else []
  have ha : (List.finRange R).flatMap p = (List.range R).flatMap a := by
    have he : (List.finRange R).map Fin.val = List.range R := by
      apply List.ext_getElem <;> simp
    rw [← he,List.flatMap_map]
    exact List.flatMap_congr (fun i _ => by simp [a])
  refine ⟨p,fun i => (hp' i).2.2.2.1,fun i => (hp' i).2.2.2.2,?_⟩
  rw [ha]
  suffices ∀ j, j ≤ R → Clean (legal n m g (Fin w)) S ((List.range j).flatMap a) (U j) (j*ε) ∧
      (((List.range j).flatMap a).length:ℝ) ≤ j*G ∧
      RunsIn ((List.range j).flatMap a) (j*d) from this _ le_rfl
  intro j
  induction j with
  | zero =>
    intro _
    simp only [List.range_zero,List.flatMap_nil,h₀,Nat.cast_zero,zero_mul]
    exact ⟨Clean.nil _ _,by simp,RunsIn.empty⟩
  | succ j ih =>
    intro hj
    have hj' : j < R := hj
    obtain ⟨hc,hg,hd⟩ := ih hj'.le
    obtain ⟨hc',hg',hd',_⟩ := hp' ⟨j,hj'⟩
    have ht := hc.append hc' (hu j hj') (hs j hj')
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,
      show a j = p ⟨j,hj'⟩ from dite_eq_left hj',← hv j hj',
      Nat.cast_succ,add_mul,one_mul,add_mul,one_mul,Nat.succ_mul j d]
    refine ⟨ht,?_,hd.serial hd'⟩
    rw [List.length_append,Nat.cast_add]
    exact add_le_add hg hg'

theorem repeatShort (U V : ℕ → Op n m g) (h₀ : U 0 = 1)
    (hu : ∀ i < R, U i ∈ unitaryGroup _ ℂ)
    (hs : ∀ i < R, ∀ ψ, S ψ → S (U i *ᵥ ψ))
    (hv : ∀ i < R, V i * U i = U (i+1))
    (hp : ∀ i < R, Scheduled S (V i) ε w G d l r) :
    Scheduled S (U R) (R*ε) w (R*G) (R*d) l (R*r+1+r+1) := by
  obtain ⟨p,hsrc,hx,hc,hg,hd⟩ := sequence U V h₀ hu hs hv hp
  refine ⟨_,hc,hg,hd,.flatMap _ (fun i => (hsrc i).mono (by omega)),⟨?_⟩⟩
  exact (Uniform.Walk.loop (fun i => (hx i).some)).mono le_rfl (by omega) (by omega)

end Scheduled

end CoulombDynamics.Execution
