module

public import CoulombDynamics.Leaf.FeedSize

/-!
# A one-step implementation of a geometric impact

The endpoint pair and the address position are fixed by the
program. All variable fields enter through the static input bank.
The same step works for a bare or a windowed attempt.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator

open CoulombDynamics.Model CoulombDynamics.Frame
open scoped Classical


open CoulombDynamics.Leaf.Expr CoulombDynamics.Leaf.Formula
namespace Walk

variable {X : Type*} {I : Type} {E : X → I → ℤ} {a b d j m q : ℕ}
  {U W : X → Walk m (Position q)} {A : X → Prop} {p : X → Polar} {v : X → ℝ}

variable {H : ℕ} {M : X → Position q → Marker} {p₀ : Parameters}

def strikeCost (H s b : ℕ) := 2*b+2*Feed.runCost H s b+12

def Builds.strike {κ w : X → ℝ} (e : Pair q) (i : Fin q) (s : ℕ)
    (hg : FitsGrid m H) (on : Bool) (F : Feed I) (hf : F.Fits b)
    (he : ∀ x, F.Matches (E x) p₀ (κ x) (w x) (M x e.2)) :
    Builds E a (strikeCost H s b) (fun x =>
      Walk.strike (m:=m) i e (M x e.2).electron (blow s p₀ (κ x) (w x) on (M x) e)) := by
  let t := F.pair.static (Register q)
  let y := (F.make m s on e i).run
  let v := Land.step i e t y
  have ht : t.term.weight ≤ 2*b :=
    (F.pair.weight_static _).trans (Nat.mul_le_mul_left 2 hf.pair)
  have hfit : v.Bounded (strikeCost H s b) :=
    Land.bounded i e _ _ ht (hf.cost hg s on e i)
  refine ⟨[v],(Script.Fits.one hfit).mono (by unfold strikeCost; omega) le_rfl,?_⟩
  intro u k hl x r z hx hz
  have hu := he u
  have hpair : t.holds (Sum.elim (E u) (store x r z)) ↔ (M u e.2).electron :=
    (F.pair.holds_static _ _).trans hu.pair
  have hm := F.run (x:=x) (r:=r) (z:=z) s on e i hu
  have ht' := Land.next i e t y hpair hm
  have hy := blow_legal s p₀ (κ u) (w u) on (M u) e (r i.val) hx
  refine ⟨z,hy,hz,fun _ _ => rfl,?_⟩
  have hr := Script.Run.one (u:=v) (σ:=E u) (hx.store_small hl r hz)
    (by rw [ht']; exact hy.store_small hl _ hz)
  have hv : v.value (E u) (store x r z) =
      (blow s p₀ (κ u) (w u) on (M u) e x (r i.val)).polar := hm.2.2
  rw [ht',hv] at hr
  exact hr

end Walk
end CoulombDynamics.Leaf
