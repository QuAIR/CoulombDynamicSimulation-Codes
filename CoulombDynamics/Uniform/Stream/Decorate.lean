module

public import CoulombDynamics.Uniform.Stream.Mapped

/-!
# Attaching a local source description without changing a single branch
-/

@[expose] public section
namespace CoulombDynamics.Uniform.Stream

open Execution

variable {α β : Type} {g : β → α} {P : β → Prop} {b d v : ℕ}

theorem fits_map_iff (g : β → α) (s : Stream β) :
    (s.map g).Fits b d ↔ s.Fits b d := by
  induction s generalizing d <;> simp_all [map,Fits]

theorem bound_map_iff (g : β → α) (s : Stream β) :
    (s.map g).Bound b d v ↔ s.Bound b d v := by
  constructor
  · intro h
    exact ⟨(fits_map_iff g s).mp h.fits,by simpa using h.nodes⟩
  exact fun h => h.map g

theorem decorate_leaf (p : List α) (h : ∀ x ∈ p, ∃ y, g y = x ∧ P y) :
    ∃ q : List β, q.map g = p ∧ ∀ y ∈ q, P y := by
  induction p with
  | nil => exact ⟨[],rfl,by simp⟩
  | cons x p ih =>
    obtain ⟨y,rfl,hy⟩ := h x List.mem_cons_self
    obtain ⟨q,hq,hh⟩ := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    refine ⟨y::q,by rw [List.map_cons,hq],?_⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl|ha
    · exact hy
    exact hh _ ha

theorem decorate (s : Stream α) (h : ∀ x ∈ s.emit, ∃ y, g y = x ∧ P y) :
    ∃ t : Stream β, t.map g = s ∧ ∀ y ∈ t.emit, P y := by
  induction s with
  | leaf p =>
    obtain ⟨q,hq,hq'⟩ := decorate_leaf p h
    exact ⟨.leaf q,by rw [map,hq],hq'⟩
  | append s t is it =>
    obtain ⟨a,ha,ha'⟩ := is (fun x hx => h x (List.mem_append_left _ hx))
    obtain ⟨b,hb,hb'⟩ := it (fun x hx => h x (List.mem_append_right _ hx))
    exact ⟨.append a b,by rw [map,ha,hb],fun x hx =>
      (List.mem_append.mp hx).elim (ha' x) (hb' x)⟩
  | loop n f ih =>
    have hf : ∀ i, ∃ t : Stream β, t.map g = f i ∧ ∀ y ∈ t.emit, P y := by
      intro i
      apply ih i
      intro x hx
      exact h x (List.mem_flatMap.mpr ⟨i,by simp,hx⟩)
    choose a ha hb using hf
    refine ⟨.loop n a,by simp only [map,ha],?_⟩
    intro y hy
    obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hy
    exact hb i _ hi

end CoulombDynamics.Uniform.Stream
