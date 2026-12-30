module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Partition.MarkedFrame
public import CoulombDynamics.Workspace.Borrow.DriverWalk

/-!
# Restoring physical tags at the boundary of a numerical stream

A pointwise erasure identity holds on the full stream, including idle
rows. Every decoded note has a physical gate in the specified walk.
-/

@[expose] public section
noncomputable section

namespace CoulombDynamics.Partition.Macro

open Execution CoulombDynamics.Uniform

variable {α β D : Type} {w : ℕ}

theorem map_congr (s : Stream α) (f g : α → β) (h : ∀ a ∈ s.emit, f a = g a) :
    s.map f = s.map g := by
  induction s with
  | leaf p =>
    rw [Stream.map,Stream.map]
    exact congrArg Stream.leaf (List.map_congr_left h)
  | append x y hx hy =>
    rw [Stream.map,Stream.map,hx (fun a ha => h a (by simp [ha])),
      hy (fun a ha => h a (by simp [ha]))]
  | loop n x ih =>
    rw [Stream.map,Stream.map]
    apply congrArg (Stream.loop n)
    funext i
    apply ih
    intro a ha
    exact h a (List.mem_flatMap.mpr ⟨i,by simp,ha⟩)

variable [Address D]

theorem recover_all {s : Stream (Note w)} {t : Stream (Gate D)}
    (h : s.map Note.line = t.map (stamp address)) (d : D)
    (r : Line → Gate D) (hr : r ∘ stamp address = id) :
    (s.map (Note.recover d)).map Tagged.gate = t := by
  have he : (s.emit.map Note.line) = t.emit.map (stamp address) := by
    rw [← Stream.emit_map,h,Stream.emit_map]
  have hh : ∀ x ∈ s.emit, (Tagged.gate ∘ Note.recover d) x = (r ∘ Note.line) x := by
    intro x hx
    have hm : x.line ∈ t.emit.map (stamp address) :=
      he ▸ List.mem_map_of_mem hx
    obtain ⟨g,_,hg⟩ := List.mem_map.mp hm
    change (x.recover d).gate = r x.line
    rw [Note.recover_gate d x g hg.symm,← hg]
    exact (congrFun hr g).symm
  rw [twice_map,map_congr s _ _ hh,← twice_map,h,twice_map,hr,map_self]

def restoreTags {s : Stream (Note w)} {t : Stream (Gate D)}
    (port : Stream.Port s) (h : s.map Note.line = t.map (stamp address))
    (d : D) (r : Line → Gate D) (hr : r ∘ stamp address = id) : Marked w t where
  code := s.map (Note.recover d)
  decode := recover_all h d r hr
  port := port.map (Note.recover d)

end CoulombDynamics.Partition.Macro
