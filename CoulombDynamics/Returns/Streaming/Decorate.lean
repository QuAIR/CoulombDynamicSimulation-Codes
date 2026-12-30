module

public import CoulombDynamics.Returns.Streaming.Encoded
public import CoulombDynamics.Uniform.Rotation.Stream

/-!
# Every output delimiter survives finite-precision rendering
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Returns.Streaming

open Execution Fermion Model FinalTime.Builder

open CoulombDynamics.Frame CoulombDynamics.Uniform CoulombDynamics.Uniform.Rotation

variable {W : Type} {c b : ℕ} {l : Timeline W}

def Allowed (c : ℕ) (a : Option (Source W)) : Prop :=
  ∀ i, a = some i → Admitted c i

theorem choose_symbol (h : ∀ z ∈ l, Program.Printable c z.gates) :
    ∀ x ∈ marked l, ∃ y, Option.map interpret y = x ∧ Allowed c y := by
  intro x hx
  obtain ⟨z,hz,hx⟩ := List.mem_flatMap.mp hx
  rcases List.mem_append.mp hx with hx|hx
  · obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hx
    obtain ⟨s,rfl,hs⟩ := describe_gate (h z hz g hg)
    exact ⟨some s,rfl,fun i hi => Option.some.inj hi ▸ hs⟩
  obtain rfl := List.mem_singleton.mp hx
  exact ⟨none,rfl,by simp [Allowed]⟩

theorem take_segment {p : Program W} {t : List (Option (Source W))}
    {q : List (Option (Gate W))}
    (he : t.map (Option.map interpret) = p.map some ++ none::q) :
    ∃ (s : List (Source W)) (u : List (Option (Source W))),
      s.map interpret = p ∧ t = s.map some ++ none::u ∧ u.map (Option.map interpret) = q := by
  induction p generalizing t with
  | nil =>
    rcases t with _|⟨_|y,u⟩ <;> simp at he
    exact ⟨[],u,rfl,rfl,he⟩
  | cons x p ih =>
    rcases t with _|⟨_|y,u⟩ <;> simp at he
    obtain ⟨s,v,rfl,rfl,hv⟩ := ih he.2
    exact ⟨y::s,v,by rw [List.map_cons,he.1],rfl,hv⟩

theorem marked_cons (z : Segment W) (l : Timeline W) :
    marked (z::l) = z.gates.map some ++ none::marked l := by
  rw [marked,List.flatMap_cons,List.append_assoc]
  rfl

theorem render_marked [Fintype W] [DecidableEq W] (b : ℕ)
    {t : List (Option (Source W))} (he : t.map (Option.map interpret) = marked l)
    (h : ∀ i ∈ t, Allowed c i) :
    ∃ k : Timeline W, t.map (Option.map (finiteGate b)) = marked k ∧
      Encoded b c k ∧ Edits (unitError b) l k := by
  induction l generalizing t with
  | nil =>
    have ht : t = [] := List.map_eq_nil_iff.mp he
    exact ⟨[],by rw [ht]; rfl,by simp [Encoded],.nil⟩
  | cons z l ih =>
    rw [marked_cons] at he
    obtain ⟨s,u,he',rfl,hu⟩ := take_segment he
    have hs : ∀ i ∈ s, Admitted c i := fun i hi =>
      h _ (List.mem_append_left _ (List.mem_map.mpr ⟨i,hi,rfl⟩)) i rfl
    obtain ⟨k,hk,hk',hed⟩ := ih hu (fun i hi =>
      h _ (List.mem_append_right _ (List.mem_cons_of_mem _ hi)))
    have hp := finite_pointwise hs b
    rw [he'] at hp
    refine ⟨⟨z.gap,s.map (finiteGate b)⟩::k,?_,?_,.cons _ hp hed⟩
    · rw [marked_cons,List.map_append,List.map_cons,hk,List.map_map,List.map_map]
      rfl
    intro y hy
    rcases List.mem_cons.mp hy with rfl|hy
    · exact ⟨s,fun i hi => (hs i hi).1,run_map s b⟩
    exact hk' _ hy

end CoulombDynamics.Returns.Streaming
