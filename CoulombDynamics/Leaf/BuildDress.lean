module

public import CoulombDynamics.Leaf.BuildAverage

/-!
# Linear assembly of the decorated chain

The countdown is determined by the immutable control registers.
At every position we place a selected inverse on one side of
the pending walk, or skip it. Only one copy of that walk is
present at any point.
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

variable {α : Type*} {J q : ℕ} (P : Pattern α J q)

def countdown (d : ℕ) : ℕ → ℕ
  | 0 => P.choice d (q-(d+1))
  | l+1 =>
    let v := countdown d l
    if v = 0 then P.choice (d-(l+1)) (q-d+l) else v-1

theorem countdown_le (d l : ℕ) : P.countdown d l ≤ d := by
  induction l with
  | zero => exact P.choice_le _ _
  | succ l ih =>
    rw [countdown]
    dsimp only
    split
    · exact (P.choice_le _ _).trans (Nat.sub_le _ _)
    · omega

end Pattern

open CoulombDynamics.Leaf.Expr CoulombDynamics.Leaf.Formula
namespace Walk

variable {X : Type*} {I : Type} {E : X → I → ℤ} {a b d j m q : ℕ}
  {U W : X → Walk m (Position q)} {A : X → Prop} {p : X → Polar} {v : X → ℝ}

variable {H s : ℕ} {M : X → Position q → Marker} {p₀ : Parameters} {κ w : X → ℝ}

variable {J : ℕ} {P : X → Pattern (Position q) J q} {D : X → ℝ} {u : X → ℕ}

def Timers (E : X → I → ℤ) (b : ℕ) (P : X → Pattern (Position q) J q) :=
  ∀ d, d < q → ∀ l, l < d → Flag E b (fun x => (P x).countdown d l = 0)

def Timers.mono (h : Timers E b P) (hb : b ≤ j) : Timers E j P :=
  fun d hd l hl => (h d hd l hl).mono hb

namespace Survey
variable {k l : ℕ}

def insertCost (q J H s b : ℕ) :=
  2*suffixCost q J H s b + 32*directionCost q b + 32*b + 300

def roundCost (q J H s b : ℕ) := insertCost q J H s b + averageCost q b

def coreCost (q J H s b : ℕ) :=
  suffixCost q J H s b + q*roundCost q J H s b + averageCost q b

def dress (h : Survey E m H b P p₀ M κ D) (ht : Timers E b P)
    (hd : d < q) (hk : l+k = d) (ha : a ≤ 2) (s : ℕ) (hw : Builds E a j W) :
    Builds E a (j+k*roundCost q J H s b)
      (fun x => (P x).dress s p₀ (M x) (κ x) (D x) (q-(d+1)) k (q-d+l)
        ((P x).countdown d l) (W x)) := by
  induction k generalizing l j W with
  | zero => simpa only [zero_mul,add_zero,Pattern.dress] using hw
  | succ k ih =>
    have hi : q-(d+1)+k < q := by omega
    have hl : q-d+l < q := by omega
    have hc := ht d hd l (by omega)
    have hu := h.outer hi hl ha s
    let r (x : X) := (P x).tag (q-(d+1)+(k-(P x).choice k (q-d+l)))
    have hp := hw.insert hu (i:=r) (direction h.read hi hl) hc
    have hg := ih (l:=l+1) (by omega) hp
    have hn := if_average h.read hl (show k < q by omega) hc hg
    refine (hn.mono ?_).congr ?_
    · rw [Nat.succ_mul k (roundCost q J H s b)]
      unfold roundCost insertCost
      omega
    · intro x
      rw [Pattern.dress]
      rw [Pattern.countdown]
      simp only [show d-(l+1)=k by omega,
        show q-d+(l+1)=q-d+l+1 by omega,r]

def core (h : Survey E m H b P p₀ M κ D) (ht : Timers E b P)
    (hd : d < q) (ha : a ≤ 2) (s : ℕ) :
    Builds E a (coreCost q J H s b)
      (fun x => (P x).core (m:=m) s p₀ (M x) (κ x) (D x) (q-(d+1)) (q-(d+1)) d) := by
  have hi : q-(d+1)+d < q := by omega
  have hl : q-(d+1) < q := by omega
  have hp := h.inner hi hl ha s
  have hg := h.dress ht hd (l:=0) (k:=d) (by omega) ha s hp
  refine ((average h.read hl hd hg).mono ?_).congr ?_
  · unfold coreCost; gcongr
  · intro x
    simp only [Pattern.core,Pattern.countdown,add_zero,show q-(d+1)+1=q-d by omega]

end Survey

end Walk
end CoulombDynamics.Leaf
