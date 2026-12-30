module

public import CoulombDynamics.Leaf.WalkTape

/-!
# One degree and a binary order selector

The graph-size check precedes endpoint sampling. A selected degree
uses a suffix of the common tape. Binary order padding contributes
its exact rational gain.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator

open CoulombDynamics.Model CoulombDynamics.Frame
open scoped Classical


namespace Pattern
open Walk Slots

variable {σ V : Type*} {n m g s J q k N : ℕ} {pack : Label n σ → V} {t : Finset V}
  (P : Pattern (Position q) J q) (L : Lookup (Position q) pack t)

variable [Fintype σ] [DecidableEq σ] [DecidableEq V]

def fixed (k : ℕ) (W : Walk m (Position q)) :=
  if t.card ≤ k+1 then word L (fetch P.pair (q-k) k) W else stop

theorem fixed_realizes {W : Walk m (Position q)} {F : Table (Label n σ) (Config n m g) k}
    {Y : Op n m g} {label : Fin n → Label n σ} {skew : Bool} {c b : ℝ} (hc : 0 < c)
    (h : TableLaw label F Y b skew)
    (G : ∀ w, Scaled _ (Coins m J q k) (c * (4 * rate m J (chosenScale N m J q))^k)
      (F w)) (hN : 1 ≤ N) (hq : 32 ≤ q) (hJ : 1 ≤ J) (hk : k ≤ q)
    (hr : P.Ready L (q-k) k → Realizes L W (G (P.edges L (q-k) k))
      (P.coins (q-k) k (q-k) k) (Set.Ico (q-k) (q-k+k)) s k) :
    Realizes L (P.fixed L k W) (degreeBlock hc L h G hN hq hJ hk)
      P.tape (Set.Ico 0 q) s k := by
  unfold fixed degreeBlock
  by_cases he : t.card ≤ k+1
  · rw [dite_eq_left he,ite_eq_left he]
    apply Realizes.relax
    apply Realizes.cast
    apply P.realizes_extend L
    apply realizes_word
    exact fun hv => hr (P.ready_of_valid L hv)
  · rw [dite_eq_right he,ite_eq_right he]
    apply Realizes.cast
    apply Realizes.rejected
    exact fun _ _ => Scaled.score_zero _ _

def order (i : Fin (binarySize q)) (W : Walk m (Position q)) :=
  W.times (pay (binarySize q) q i.val)

def paths (i : Fin (binarySize q)) (r : Reel m) : Paths m J q := (i,P.tape r)

omit [Fintype σ] [DecidableEq σ] [DecidableEq V] in
theorem order_realizes {W : Walk m (Position q)} {a : ℝ}
    (hq : 1 ≤ q) {F : ℕ → Op n m g} (G : ∀ j, j < q → Scaled _ (Tapes m J q q) a (F j))
    (i : Fin (binarySize q))
    (h : Realizes L W (G (i.val%q) (Nat.mod_lt _ hq)) P.tape (Set.Ico 0 q) s (i.val%q+1)) :
    Realizes L (order i W) (Scaled.degree hq G) (P.paths i) (Set.Ico 0 q) s q := by
  let : NeZero q := ⟨by omega⟩
  unfold order Scaled.degree paths
  apply Realizes.cast
  apply Realizes.binary
  exact h.mono (Nat.mod_lt _ hq)

end Pattern
end CoulombDynamics.Leaf
