module

public import CoulombDynamics.Uniform.Stream.Decorate

/-!
# Transport of a measured walk onto a specified label sequence

This argument is used only to transfer an existing depth and work
certificate. The actual labelling algorithm retains its own cursor.
No symbol can be replaced by a different description of the same gate.
-/

@[expose] public section
namespace CoulombDynamics.Uniform.Stream

variable {ι α β : Type} {g : β → α}

theorem cut_map {p : List β} {a b : List α} (h : p.map g = a ++ b) :
    ∃ x y : List β, p = x ++ y ∧ x.map g = a ∧ y.map g = b := by
  refine ⟨p.take a.length,p.drop a.length,(List.take_append_drop ..).symm,?_,?_⟩
  · rw [List.map_take,h,List.take_left]
  rw [List.map_drop,h,List.drop_left]

theorem cut_many [DecidableEq ι] (f : ι → List α) {l : List ι} {p : List β}
    (hl : l.Nodup) (h : p.map g = l.flatMap f) :
    ∃ u : ι → List β, p = l.flatMap u ∧ ∀ i ∈ l, (u i).map g = f i := by
  induction l generalizing p with
  | nil =>
    exact ⟨fun _ => [],List.map_eq_nil_iff.mp h,by simp⟩
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hl
    rw [List.flatMap_cons] at h
    obtain ⟨x,y,rfl,hx,hy⟩ := cut_map h
    obtain ⟨u,rfl,hu⟩ := ih hl hy
    let v (j : ι) := if j = i then x else u j
    have hv : ∀ j ∈ l, v j = u j := by
      intro j hj
      have hji : j ≠ i := by rintro rfl; contradiction
      exact ite_eq_right hji
    refine ⟨v,?_,?_⟩
    · rw [List.flatMap_cons,show v i = x from ite_eq_left rfl]
      exact congrArg (x ++ ·) (List.flatMap_congr hv).symm
    intro j hj
    rcases List.mem_cons.mp hj with he|hj
    · subst j
      simpa only [v,ite_true] using hx
    rw [hv j hj]
    exact hu j hj

theorem reattach (s : Stream α) {p : List β} (h : p.map g = s.emit) :
    ∃ t : Stream β, t.map g = s ∧ t.emit = p := by
  induction s generalizing p with
  | leaf q =>
    exact ⟨.leaf p,congrArg leaf h,rfl⟩
  | append s t hs ht =>
    obtain ⟨x,y,rfl,hx,hy⟩ := cut_map (h.trans (emit_append s t))
    obtain ⟨a,ha,ha'⟩ := hs hx
    obtain ⟨b,hb,hb'⟩ := ht hy
    exact ⟨.append a b,by rw [map,ha,hb],by rw [emit_append,ha',hb']⟩
  | loop n f ih =>
    obtain ⟨u,rfl,hu⟩ := cut_many _ (List.nodup_finRange n) (h.trans (emit_loop n f))
    have hv := fun i => ih i (hu i (by simp))
    choose a ha hb using hv
    exact ⟨.loop n a,by simp only [map,ha],by simp only [emit_loop,hb]⟩

end CoulombDynamics.Uniform.Stream
