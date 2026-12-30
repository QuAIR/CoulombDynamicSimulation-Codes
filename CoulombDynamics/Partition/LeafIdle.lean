module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Partition.LeafSolver

/-!
# The complete small-window stage fixes the all-zero input
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition

open Execution Workspace Workspace.Borrow ColorWord
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 600000

namespace Bank

variable {I W : Type} [Fintype W] [DecidableEq W]

theorem line_idle (p : I → Program W) (h : ∀ i, Sends (p i) 0 0) (l : List I) :
    Sends (line p l) 0 0 := by
  induction l with
  | nil => simp [line,Sends]
  | cons i l ih => exact (h i).append ih

theorem array_idle [Fintype I] [Address I] (p : I → Program W) (h : ∀ i, Sends (p i) 0 0) :
    Sends (array p) 0 0 := line_idle p h _

end Bank

namespace Window.LeafTransfer

variable {M : Type} [Fintype M] {S Q w m g k : ℕ} (e : Plan k S Q)

omit [Fintype M] in
theorem state_zero : state (S := S) (w := w) (m := m) (g := g) k Q M 0 0 0 = 0 := by
  funext i
  rcases i with a|⟨i,j⟩|a|a
  · rfl
  · change digits _ 0 j = 0
    rw [digits_zero]; rfl
  · rfl
  · rfl

theorem transfer_idle (h : S * leafWidth Q < 2^(2*w)) :
    Moves (transfer e w m g M) 0 0 := by
  have hm : Transit.Match (flat (L := leafWidth Q) (S := S)) (0 : Fin S → ℕ)
      (0 : Fin S → Bits (Row w m g)) 0 0 0 :=
    ⟨fun _ => .inl ⟨rfl,rfl⟩,fun _ _ _ hn => False.elim (hn rfl),fun _ _ => rfl⟩
  have ha := probe_moves (k := k) (Q := Q) (M := M) (0 : Bits (Array S w m g)) 0 (by
    change (LeafKey.program Q S w).run 0 = _
    rw [LeafKey.zero]
    funext i
    change 0 = digits _ 0 i.2
    rw [digits_zero]; rfl)
  have hb := channel_moves (M := M) e h _ _ _ _ hm
  have h₀ : Sum.elim (0 : Bits (Array S w m g)) (0 : Bits (Scratch k S Q w m g M)) = 0 := by
    funext i; cases i <;> rfl
  have hc := ha.append hb
  change Moves _ _ (state k Q M (0 : Bits (Array S w m g)) 0 0) at hc
  rwa [state_zero,h₀] at hc

variable [DecidableEq M]

theorem idle {q : Program (LeafBus Q w m g ⊕ M)} (h : S * leafWidth Q < 2^(2*w))
    (hq : Sends q 0 0) : Sends (solve e q) 0 0 := by
  have ht : Sends (Code.compile (transfer e w m g M)) 0 0 := transfer_idle e h
  exact (ht.append (Bank.array_idle _ (fun _ => Sends.onWires _ hq rfl))).append ht.inverse

end Window.LeafTransfer

end CoulombDynamics.Partition
