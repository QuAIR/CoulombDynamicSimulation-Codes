module

public import CoulombDynamics.Uniform.Stream.Packed

/-!
# Worst-case work of one packed dispatch

Along a single path the controller obtains at most one child per level
and scans at most one bounded leaf. These estimates hold for any cursor
value, including a stale index at the end of a loop.
-/

@[expose] public section
namespace CoulombDynamics.Uniform.Stream.Cursor

variable {α : Type} {B d i r : ℕ} {s : Stream α}

structure Within (d r : ℕ) (a : Dispatch α) : Prop where
  nodes : a.nodes ≤ d+1
  probes : a.probes ≤ d
  scans : a.scans ≤ r

theorem within_close : Within d r (close (α:=α)) :=
  ⟨Nat.succ_le_succ (Nat.zero_le _),Nat.zero_le _,Nat.zero_le _⟩

theorem within_burst {p : List α} (h : p.length ≤ r) : Within d r (burst p i) :=
  ⟨Nat.succ_le_succ (Nat.zero_le _),Nat.zero_le _,(seek_eq p i 0).2.trans h⟩

theorem within_descend {resume : Unit → Dispatch α} {j : ℕ}
    (h : Within d r (resume ())) : Within (d+1) r (descend B i j resume) := by
  unfold descend
  split
  · exact ⟨Nat.succ_le_succ (Nat.zero_le _),Nat.zero_le _,Nat.zero_le _⟩
  exact ⟨Nat.succ_le_succ h.nodes,Nat.succ_le_succ h.probes,h.scans⟩

theorem within_dispatch (h : Fits r s d) (B x : ℕ) : Within d r (dispatch B s x) := by
  induction s generalizing d x with
  | leaf p =>
    rw [dispatch]
    split
    · exact within_close
    exact within_burst h
  | append s t hs ht =>
    rw [Fits] at h
    cases d with
    | zero => omega
    | succ d =>
      simp only [dispatch]
      split
      · exact within_close
      split
      · exact within_descend (hs h.2.1 _)
      split
      · exact within_descend (ht h.2.2 _)
      exact within_close
  | loop n f ih =>
    rw [Fits] at h
    cases d with
    | zero => omega
    | succ d =>
      simp only [dispatch]
      split
      · exact within_close
      split
      · exact within_descend (ih _ (h.2 _) _)
      exact within_close

end CoulombDynamics.Uniform.Stream.Cursor
