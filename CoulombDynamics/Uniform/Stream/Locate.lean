module

public import CoulombDynamics.Uniform.Stream.Service
public import CoulombDynamics.Uniform.Stream.ClockFees

/-!
# Locating the precise request behind an emitted clock event
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Uniform.Navigation

open Execution Machine CoulombDynamics.Uniform.Stream CoulombDynamics.Uniform.Stream.Cursor

variable {α : Type} {B d r w x j : ℕ} {s : Stream α} {e : Dispatch α}

theorem event_at (he : e ∈ reports B s j x) :
    ∃ k, dispatch B s (serve B s (fun _ _ => ()) k x ()).2 = e := by
  induction j generalizing x with
  | zero => simp [reports] at he
  | succ j ih =>
    rw [reports] at he
    split at he
    · simp at he
    next hx =>
      rcases List.mem_cons.mp he with rfl|h
      · exact ⟨0,rfl⟩
      obtain ⟨k,hk⟩ := ih h
      exact ⟨k+1,by rw [serve,ite_eq_right hx]; exact hk⟩

theorem event_witness (p : Port s)
    (h : ∀ k, (p.relay B (fun _ _ => ()) k ()).2 < 2^w)
    (he : e ∈ reports B s j 1) :
    ∃ z, z < 2^w ∧ dispatch B s z = e := by
  obtain ⟨k,hk⟩ := event_at he
  refine ⟨_,?_,hk⟩
  simpa only [Port.relay,p.read_eq,Port.pump_eq] using h k

open Clock
open Clock.Board

variable {n m g C L a : ℕ} {t : Overhead}
    {D : Board n m g C L a t} {p : List (Packet C L a)}
    {y : Report n m g L t}

theorem row_at (z : ℕ) (hy : y ∈ D.log z p) :
    ∃ u q v, p = u ++ q::v ∧
      y ∈ events D.reference.cap D.reference.rate
        (D.row (D.reference.carry z (u.map D.requestOf)) q) := by
  induction p generalizing z with
  | nil => simp [Board.log] at hy
  | cons q p ih =>
    rw [Board.log] at hy
    rcases List.mem_append.mp hy with h|h
    · exact ⟨[],q,p,rfl,h⟩
    obtain ⟨u,i,v,he,hm⟩ := ih _ h
    exact ⟨q::u,i,v,by rw [he]; rfl,hm⟩

theorem lookup (hs : D.Safe p) (hy : y ∈ D.log 0 p) :
    ∃ u q v, p = u ++ q::v ∧
      let z := D.reference.carry 0 (u.map D.requestOf)
      ∃ i, i < 2^memory t L ∧ dispatch (Walk.radix D.reference.cap D.reference.rate)
        (D.row z q) i = y := by
  obtain ⟨u,q,v,he,hm⟩ := row_at _ hy
  have h := hs u q v he
  refine ⟨u,q,v,he,?_⟩
  intro z
  exact event_witness (D.port z q) (h.2.2 (fun _ _ => ()) ()).2 hm

end CoulombDynamics.Uniform.Navigation
