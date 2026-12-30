module

public import CoulombDynamics.Leaf.Packet

/-!
# Group selection as a walk on a fixed cache

A draw determines the cache independently of the data registers.
Invalid draws use the empty support. The returned request is always
the original request, even on rejected branches.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator

open CoulombDynamics.Model CoulombDynamics.Frame
open scoped Classical


open Slots

namespace Request
variable {w q W : ℕ} (r : Request w q)

def selected (W : ℕ) := if h : r.Valid W then h.picked else ∅

theorem selected_le (W : ℕ) : (r.selected W).card ≤ q+1 := by
  unfold selected
  split
  next h => exact h.small
  · simp

theorem selected_eq (h : r.Valid W) : r.selected W = h.picked := dite_eq_left h

theorem selected_card (h : r.Valid W) : (r.selected W).card = r.size :=
  (congrArg Finset.card (r.selected_eq h)).trans h.card

def focus {β V : Type*} (C : Catalog β V) (e : Fin W ↪ V) :
    Lookup (Position q) C.pack ((r.selected W).map e) :=
  C.lookup e (r.selected W) (r.selected_le W)

def address {m : ℕ} {α : Type*} (A : Reel m → α) (u : Reel m) : GroupPaths w q α :=
  (r.count,r.draw,A u)

def walk {m : ℕ} {α : Type*} (W f : ℕ) (U : Walk m α) : Walk m α :=
  if r.Valid W then U.adjust (fun _ _ p => r.weight W f p) else Walk.stop

variable {n m g f N s : ℕ} {σ V α : Type*} {A : ℝ}
  [Fintype α] [deq : DecidableEq α] [Nonempty α]
  {B : Finset V → Op n m g}
  (C : Catalog (Label n σ) V)
  (e : Fin W ↪ V) (P : ∀ t : Finset (Fin W), t.card ≤ q+1 →
    Scaled (Config n m g) α (A * supportCost N t.card) (B (t.map e)))
  (hN : 1 ≤ N) (hA : 0 < A) (hW : f * W ≤ 8*N) (hw : W ≤ w)
  (hh : ∀ t, B t ≠ 0 → 1 ≤ t.card ∧ t.card ≤ q+1)

theorem realizes {U : Walk m (Position q)} {D : Reel m → α}
    (h : Walk.Realizes (r.focus C e) U (P (r.selected W) (r.selected_le W))
      D (Set.Ico 0 q) s q) :
    Walk.Realizes (r.focus C e) (r.walk W f U) (groupBlock e P hN hA hW hw hh)
      (r.address D) (Set.Ico 0 q) s q := by
  unfold walk
  split
  next hr =>
    apply h.adjust
    intro x y v u p _ ht
    apply group_trace _ _ _ _ _ _ _ hr
    have he : r.selected W = hr.picked := r.selected_eq hr
    have aux : ∀ t ht l hl, t = l →
        (P t ht).Trace s q (x,D v) (y,D u) p → (P l hl).Trace s q (x,D v) (y,D u) p := by
      intro t ht l hl e
      subst l
      exact id
    exact aux _ _ _ _ he ht
  next hr =>
    apply Walk.Realizes.rejected
    exact fun x u => group_zero_score _ _ _ _ _ _ _ hr x (D u)

end Request
end CoulombDynamics.Leaf
