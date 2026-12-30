module

public import CoulombDynamics.Leaf.Serial
public import CoulombDynamics.Leaf.Quantify

/-!
# Compiling exact support tests

Lookup types may vary between inputs. The checked formulas
are shared by all such types and see only the integer positions,
presence bits and row count.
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

variable {β : Type} {V : X → Type} {pack : ∀ x, β → V x} {t : ∀ x, Finset (V x)}
  {L : ∀ x, Lookup (Position q) (pack x) (t x)} {k : ℕ}
  {v : X → Assignment (Position q) k}

structure Located (E : X → I → ℤ) (b : ℕ)
    (L : ∀ x, Lookup (Position q) (pack x) (t x)) where
  serial : ∀ x, (L x).Serial
  valid : ∀ i, Flag E b (fun x => (L x).valid i)
  count : NatField E b (fun x => (t x).card)
  small : ∀ x, (t x).card ≤ q+1

structure Written (E : X → I → ℤ) (b : ℕ) (v : X → Assignment (Position q) k) where
  left : ∀ i, NatField E b (fun x => code (v x i).1)
  right : ∀ i, NatField E b (fun x => code (v x i).2)

def Located.mono (h : Located E b L) (hb : b ≤ d) : Located E d L :=
  ⟨h.serial,fun i => (h.valid i).mono hb,h.count.mono hb,h.small⟩

def Written.mono (h : Written E b v) (hb : b ≤ d) : Written E d v :=
  ⟨fun i => (h.left i).mono hb,fun i => (h.right i).mono hb⟩

def Located.endpoint (h : Located E b L) {i : X → Position q}
    (hi : NatField E b (fun x => code (i x))) :
    Flag E (Flag.lookupCost (codeCount q) b b) (fun x => (L x).valid (i x)) := by
  refine (Flag.select (fun j x => (L x).valid (whereAt q j)) hi
    (fun j _ => h.valid (whereAt q j)) (fun x => code_lt (i x))).congr ?_
  intro x
  rw [whereAt_code]

def slot {i : X → Position q} (hi : NatField E b (fun x => code (i x))) :
    NatField E (b+4) (fun x => (i x).1.val) := by
  refine (hi.div (NatField.small E 2 le_rfl)).congr ?_
  intro x
  unfold code
  split <;> omega

def rowCost (q b : ℕ) := 2*(2*(b+4)+2*(q+2)+5)+11

def Written.row (h : Written E b v) (r : ℕ) (hr : r < q+1) (i : Fin k) :
    Flag E (rowCost q b) (fun x => (v x i).1.1.val = r ∨ (v x i).2.1.val = r) := by
  have g := NatField.small E r hr.le
  exact (((slot (i:=fun x => (v x i).1) (h.left i)).eq g).or
    ((slot (i:=fun x => (v x i).2) (h.right i)).eq g)).mono (by unfold rowCost; omega)

def wordTest (q b k : ℕ) :=
  1+k*(Flag.lookupCost (codeCount q) b b+Flag.lookupCost (codeCount q) b b+3+3) +
    (1+(q+1)*(q+1+1+b+3+(1+k*(rowCost q b+4+3)+4)+3+3))+3

def Located.test [DecidableEq β] [∀ x, DecidableEq (V x)] (h : Located E b L)
    (hw : Written E b v) : Flag E (wordTest q b k) (fun x => (L x).validWord (v x)) := by
  have he := Flag.every (n:=k)
    (fun i x => (L x).valid (v x i).1 ∧ (L x).valid (v x i).2)
    fun i => (h.endpoint (i:=fun x => (v x i).1) (hw.left i)).and
      (h.endpoint (i:=fun x => (v x i).2) (hw.right i))
  have hc := Flag.below (fun r x => ∃ i, (v x i).1.1.val = r ∨ (v x i).2.1.val = r)
    h.count h.small fun r hr => Flag.some (n:=k)
      (fun i x => (v x i).1.1.val = r ∨ (v x i).2.1.val = r) (hw.row r hr)
  exact (he.and hc).congr (fun x => ((h.serial x).word _).symm)

end Walk
end CoulombDynamics.Leaf
