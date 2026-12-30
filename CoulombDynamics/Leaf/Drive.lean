module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Leaf.TimerInput

/-!
# Converting the walk compiler into a circuit generator

A single raw scheme works across the full family of represented
inputs. The output formulas may use the final cache and the
immutable registers, with the snapshots left arbitrary.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator

open CoulombDynamics.Model CoulombDynamics.Frame
open scoped Classical


open CoulombDynamics.Execution CoulombDynamics.Workspace
open CoulombDynamics.Leaf.Formula CoulombDynamics.Leaf.Expr
namespace Timer

variable {X : Type*} {D : Type} {q J a b j k w : ℕ} {x : X → Bits D}
  {P : X → Pattern (Position q) J q}

variable {m t u s : ℕ} {U : X → Walk m (Position q)}
  {v : X → Position q → Lattice} {r : X → Reel m} {Y : X → Bits D} {ticket : X → ℕ}

def finalState (x : X → Bits D) (P : X → Pattern (Position q) J q)
    (U : X → Walk m (Position q)) (v : X → Position q → Lattice) (r : X → Reel m)
    (z : X → Memo q) (i : X) : Pins D q ⊕ Register q → ℤ :=
  let a := U i (v i) (r i)
  Sum.elim (state x P q i) (Walk.store a.data a.address (z i))

def width (q k a b t u s : ℕ) :=
  Script.width k b b s u + (k+1)*updateCost q a + (k+1)*(t+1)+1

def budget (d q k a b t u s : ℕ) :=
  let w := width q k a b t u s
  Script.checkedCost d (d+q*q+Fintype.card (Register q)) w
    (inputCost d q w a (t+1)) b b s u

variable [Fintype D] [Address D] [DecidableEq D]

theorem final_state {I D : Type} {c : Script I D} {σ : I → ℤ} {r t : D → ℤ} {p : Polar}
    (h : Script.Run k σ c r t p) : c.foldl (Update.next σ) r = t := by
  induction h with
  | nil => rfl
  | cons _ _ ih => exact ih

def drive (h : ∀ i : Fin q, Walk.Readable (state x P i.val) a P)
    (hq : q ≤ 2^k) (hm : Walk.limit m q ≤ 2^k)
    (hp : Walk.Builds (state x P q) 0 b U)
    (hv : ∀ i, Walk.Legal m (v i))
    (hr : ∀ j, Integer (state x P q) t (fun i => Walk.store (v i) (r i) 0 j))
    (hy : ∀ z : X → Memo q, Bus (finalState x P U v r z) u Y)
    (ht : ∀ z : X → Memo q, NatField (finalState x P U v r z) u ticket)
    (s : ℕ) :
    { A : RawScheme D (width q k a b t u s) //
      (∀ mask, (A.protect.check s mask).budget ≤ budget (Fintype.card D) q k a b t u s) ∧
      ∀ i, A.Displays s (ticket i) (x i) (Y i) (U i (v i) (r i)).polar } := by
  let w := width q k a b t u s
  have hw : Script.width k b b s u ≤ w := by unfold w width; omega
  obtain ⟨c,hc,he⟩ := hp
  let z : X → Memo q := fun i j =>
    c.foldl (Update.next (state x P q i)) (Walk.store (v i) (r i) 0) (.inr (.inr j))
  have hz (i : X) : Script.Run k (state x P q i) c (Walk.store (v i) (r i) 0)
      (Walk.store (U i (v i) (r i)).data (U i (v i) (r i)).address (z i))
      (U i (v i) (r i)).polar := by
    obtain ⟨t,_,_,_,hr⟩ := he i k hm (v i) (r i) 0 (hv i) (by intro j; simp)
    have hzt : z i = t := funext (fun j => congrFun (final_state hr) (.inr (.inr j)))
    rwa [hzt]
  obtain ⟨y,yh,ye⟩ := ht z
  let f j := (hy z j).val
  have hf j := (hy z j).property.1
  have fe j := (hy z j).property.2
  obtain ⟨p,pb,pr⟩ := input (w:=w) (r:=fun i => Walk.store (v i) (r i) 0)
    h hq (by unfold w width; omega) hr (by unfold w width; omega)
  refine ⟨Script.driver p y.term f c s ((Script.width_pos _ _ _ _ _).trans_le hw),?_,?_⟩
  · intro mask
    have hb := Script.driver_cost (s:=s) p y.term f hc ((Script.width_pos _ _ _ _ _).trans_le hw)
      yh hf pb mask
    simpa only [budget,w,Pins,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin] using hb
  · intro i
    refine Script.driver_eval p y.term f hc hw yh hf _ _ (pr i) (small x P q i hq)
      (hz i) ?_ (fun _ j => fe j i)
    exact (Natural.read (finalState x P U v r z i) y).trans (congrArg Nat.cast (ye i))

end Timer
end CoulombDynamics.Leaf
