module

public import CoulombDynamics.Leaf.Located
public import CoulombDynamics.Leaf.WalkHigh
public import CoulombDynamics.Leaf.WalkLow

/-!
# Assigning and charging an address word

The charge for a path word uses the full binary register size.
Any invalid or incomplete word emits a zero score.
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
  {U W : X → Walk m (Position q)} {A : X → Prop} {p : X → Polar}

variable {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] {V : X → Type} [∀ x, DecidableEq (V x)]
  {pack : ∀ x, Label n σ → V x} {t : ∀ x, Finset (V x)}
  {L : ∀ x, Lookup (Position q) (pack x) (t x)} {k : ℕ}
  {v : X → Assignment (Position q) k}

variable {J : ℕ} {P : X → Pattern (Position q) J q}

theorem position_card (q : ℕ) : Fintype.card (Position q) = codeCount q := by
  simp [Position,Choice,codeCount,mul_comm]

def Readable.fetch (h : Readable E b P) {l : ℕ} (hl : l+k ≤ q) :
    Written E b (fun x => fetch (P x).pair l k) :=
  ⟨fun i => h.left (l+i.val) (by omega),fun i => h.right (l+i.val) (by omega)⟩

def factorCost (q : ℕ) := 2+q*(2+2*((4*(q+1)+2)+2)+2)

def factor (E : X → I → ℤ) (hk : k ≤ q) :
    Scalar E (factorCost q) (fun _ => (((Fintype.card (Position q):ℝ)^2)^k)) := by
  have hc := NatField.small E _ ((position_card q).trans_le (codeCount_le q))
  exact ((hc.scalar.pow 2).pow k).mono (show _ ≤ factorCost q by unfold factorCost; gcongr)

def wordCost (q b : ℕ) := 2*factorCost q + 9 + 13 + 24*wordTest q b q + 84

omit [Fintype σ] in
def Builds.word (h : Builds E a d W) (hl : Located E b L)
    (hv : Written E b v) (hk : k ≤ q) :
    Builds E a (d+wordCost q b) (fun x => Walk.word (L x) (v x) (W x)) := by
  have ht := (hl.test hv).mono (show _ ≤ wordTest q b q by unfold wordTest; gcongr)
  have hc := (h.times (factor E hk)).branch (Builds.stop _ _) ht
  refine (hc.mono (show _ ≤ d+wordCost q b by unfold wordCost; omega)).congr ?_
  intro x
  by_cases he : (L x).validWord (v x) <;> simp [Walk.word,he]

def fixedCost (q b : ℕ) := wordCost q b + 13 + 24*(b+(q+2)+3) + 84

omit [Fintype σ] in
def Builds.fixed (h : Builds E a d W) (hl : Located E b L)
    (hp : Readable E b P) (hk : k ≤ q) :
    Builds E a (d+fixedCost q b) (fun x => (P x).fixed (L x) k (W x)) := by
  have hw := h.word hl (hp.fetch (l:=q-k) (by omega)) hk
  have ht := hl.count.le (NatField.small E (k+1) (show k+1 ≤ q+1 by omega))
  have hc := hw.branch (Builds.stop _ _) ht
  refine (hc.mono (show _ ≤ d+fixedCost q b by unfold fixedCost; omega)).congr ?_
  intro x
  by_cases he : (t x).card ≤ k+1 <;> simp [Pattern.fixed,he]

end Walk
end CoulombDynamics.Leaf
