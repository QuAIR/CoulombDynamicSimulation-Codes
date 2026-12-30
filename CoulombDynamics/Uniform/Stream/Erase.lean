module

public import CoulombDynamics.Uniform.Stream.PortRun

/-!
# Erasing per-instruction data without changing the traversal

A pointwise map leaves the shape of a stream untouched. Resource
bounds therefore transfer in the reverse direction as well. In
particular, a second stream of descriptions cannot hide extra nodes
or duplicate any gate in the course of decoding.
-/

@[expose] public section
namespace CoulombDynamics.Uniform.Stream

open Cursor

variable {α β γ δ : Type} {b d v n : ℕ} {s : Stream α} {t : Stream β}
    {g : α → β}

theorem Fits.of_map (h : (s.map g).Fits b d) : s.Fits b d := by
  induction s generalizing d with
  | leaf p => simpa [Stream.map,Fits] using h
  | append s t hs ht =>
    rw [Stream.map,Fits] at h
    exact ⟨h.1,hs h.2.1,ht h.2.2⟩
  | loop n f ih =>
    rw [Stream.map,Fits] at h
    exact ⟨h.1,fun i => ih i (h.2 i)⟩

theorem Bound.of_map (h : t.Bound b d v) (he : s.map g = t) : s.Bound b d v := by
  subst t
  exact ⟨h.fits.of_map,by simpa only [visits_map] using h.nodes⟩

theorem map_compose (s : Stream α) (f : α → β) (g : β → γ) :
    (s.map f).map g = s.map (g ∘ f) := by
  induction s with
  | leaf p => simp [map]
  | append s t hs ht => rw [map,map,map,hs,ht]
  | loop n f ih => simp only [map,ih]

theorem decode_pointwise (h : s.map g = t)
    (f : α → γ) (u : γ → δ) (v : β → δ) (hu : ∀ i, u (f i) = v (g i)) :
    (s.map f).map u = t.map v := by
  rw [← h,map_compose,map_compose,show u ∘ f = v ∘ g from funext hu]

theorem decode_same (h : s.map g = t)
    (f : α → γ) (u : γ → β) (hu : ∀ i, u (f i) = g i) :
    (s.map f).map u = t := by
  rw [map_compose,show u ∘ f = g from funext hu,h]

theorem decode_expand (h : s.map g = t)
    (f : α → List γ) (u : γ → δ) (v : β → List δ)
    (hu : ∀ i, (f i).map u = v (g i)) :
    (s.expand f).map u = t.expand v := by
  subst t
  induction s with
  | leaf p =>
    simp only [expand,map,List.map_flatMap,List.flatMap_map]
    exact congrArg leaf (List.flatMap_congr (fun i _ => hu i))
  | append s t hs ht => rw [expand,map,map,expand,hs,ht]
  | loop n f ih => simp only [map,expand,ih]

theorem decode_loop {x : Fin n → Stream α} {y : Fin n → Stream β}
    (h : ∀ i, (x i).map g = y i) :
    (loop n x).map g = loop n y := by
  simp only [map,h]

theorem Port.project (x : Port s) (h : s.map g = t) (B j : ℕ) (rev : Bool) :
    (x.ask B rev j).map g = dispatch B (if rev then t.reverse else t) j := by
  rw [x.correct,← h]
  cases rev <;> simp only [Bool.false_eq_true,ite_false,ite_true,map_reverse,dispatch_map]

end CoulombDynamics.Uniform.Stream
