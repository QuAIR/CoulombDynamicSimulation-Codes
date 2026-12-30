module

public import CoulombDynamics.Leaf.BuildDraw

/-!
# Boolean fields and binary words

Wire formulas are closed under relabelling and assembly.
All size bounds are per bit and include empty words.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator

open CoulombDynamics.Model CoulombDynamics.Frame
open scoped Classical


open CoulombDynamics.Execution CoulombDynamics.Workspace CoulombDynamics.Leaf.Expr
namespace Formula
variable {X : Type*} {I D J : Type} {E : X → I → ℤ} {a b d w : ℕ}
  {x y : X → Bits D} {f : X → ℕ} {u v : X → ℤ} {A : X → Prop}

def Bus (E : X → I → ℤ) (b : ℕ) (x : X → Bits D) :=
  ∀ i, Flag E b (fun s => x s i = 1)

theorem bit_eq (z : Bit) : ((z.val:ℤ) ≥ 1) ↔ z = 1 := by fin_cases z <;> decide

def Flag.bit {i : I} {x : X → Bit} (h : ∀ s, E s i = (x s).val) :
    Flag E 1 (fun s => x s = 1) :=
  ⟨⟨.var i⟩,le_rfl,fun s => by simp only [Condition.holds,eval_var,h]; exact bit_eq _⟩

def Flag.choose {P Q : X → Prop} (h : Flag E d A) (p : Flag E a P) (q : Flag E b Q) :
    Flag E (d+a+b+2) (fun s => if A s then P s else Q s) := by
  obtain ⟨t,ht,h⟩ := h
  obtain ⟨r,hr,p⟩ := p
  obtain ⟨z,hz,q⟩ := q
  refine ⟨⟨t.int r.term z.term⟩,?_,?_⟩
  · simp only [Condition.int,Expr.choose,weight_branch,weight_one]; omega
  · intro s
    rw [Condition.holds,Condition.eval_int,if_congr (h s) rfl rfl]
    dsimp only
    split
    · exact p s
    · exact q s

def Flag.toNat {x : X → Bit} (h : Flag E a (fun s => x s = 1)) :
    NatField E (a+5) (fun s => (x s).val) := by
  refine (NatField.choose h (NatField.small E 1 le_rfl) (NatField.small E 0 le_rfl)).congr ?_
  intro s
  generalize x s = z
  by_cases h : z = 1
  · simp [h]
  · rw [ite_eq_right h]
    have : z = 0 := (show ∀ z : Bit, z ≠ 1 → z = 0 by decide) _ h
    simp [this]

namespace Bus

def inputs (x : X → Bits D) : Bus (fun s => bits (x s)) 1 x :=
  fun i => Flag.bit (i:=i) (fun _ => rfl)

def mono (h : Bus E a x) (he : a ≤ b) : Bus E b x := fun i => (h i).mono he

def congr (h : Bus E a x) (he : ∀ s, x s = y s) : Bus E a y := funext he ▸ h

def wire (h : Bus E a x) (f : J → D) : Bus E a (fun s i => x s (f i)) :=
  fun i => h (f i)

def join {z : X → Bits (D ⊕ J)} (h : Bus E a (fun s i => z s (.inl i)))
    (g : Bus E a (fun s i => z s (.inr i))) : Bus E a z :=
  Sum.rec h g

def rows {z : X → Bits (D × J)} (h : ∀ i, Bus E a (fun s j => z s (i,j))) :
    Bus E a z := fun ⟨i,j⟩ => h i j

def choose (p : Flag E d A) (h : Bus E a x) (g : Bus E b y) :
    Bus E (d+a+b+2) (fun s => if A s then x s else y s) := by
  intro i
  refine (Flag.choose p (h i) (g i)).congr ?_
  intro s
  by_cases hm : A s <;> simp [hm]

def constant (E : X → I → ℤ) (z : Bits D) : Bus E 1 (fun _ => z) :=
  fun i => Flag.literal E (z i = 1)

end Bus

end Formula
end CoulombDynamics.Leaf
