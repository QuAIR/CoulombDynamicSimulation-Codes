module

public import CoulombDynamics.Leaf.ComposeExpr

/-!
# A fixed instruction list for a physical transfer

The template has no dependence on the lattice cutoff, precision or
particle count. All variable data, including the shell radius and the
rounded reciprocal of pi, enter through the input fields.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Model CoulombDynamics.Uniform

structure Attempt (I : Type) where
  slot : SlotExpr I
  inv : Fraction I
  beta : Fraction I
  charge : Fraction I
  position : Fin 3 → Fraction I

namespace Attempt

inductive Field
  | pair
  | left (i : Fin 3)
  | right (i : Fin 3)
  | cutoff | shells | width | capacity | shell | slot | radius | filtering
  | κ (b : Bool)
  | w (b : Bool)
  | bound (b : Bool)
  | inv (b : Bool)
  | beta (b : Bool)
  | charge (b : Bool)
  | position (i : Fin 3) (b : Bool)

def input (i : Field) := Natural.ofTerm (Expr.var i)
def ratio (i : Bool → Field) := Fraction.load (fun b => Expr.var (i b))

def shape : SlotExpr Field where
  geometry := ⟨⟨.var .pair⟩,fun i => .var (.left i),fun i => .var (.right i)⟩
  cutoff := input .cutoff
  shells := input .shells
  width := input .width
  capacity := input .capacity
  shell := input .shell
  slot := input .slot
  radius := input .radius
  filtering := ⟨.var .filtering⟩
  κ := ratio .κ
  w := ratio .w
  bound := ratio .bound

def template : ImpactExpr Field :=
  shape.run (ratio .inv) (ratio .beta) (ratio .charge) (fun i => ratio (.position i))

variable {I : Type} (a : Attempt I)

def wire : Field → Expr I
  | .pair => a.slot.geometry.pair.term
  | .left i => a.slot.geometry.left i
  | .right i => a.slot.geometry.right i
  | .cutoff => a.slot.cutoff.term
  | .shells => a.slot.shells.term
  | .width => a.slot.width.term
  | .capacity => a.slot.capacity.term
  | .shell => a.slot.shell.term
  | .slot => a.slot.slot.term
  | .radius => a.slot.radius.term
  | .filtering => a.slot.filtering.term
  | .κ b => a.slot.κ.fields b
  | .w b => a.slot.w.fields b
  | .bound b => a.slot.bound.fields b
  | .inv b => a.inv.fields b
  | .beta b => a.beta.fields b
  | .charge b => a.charge.fields b
  | .position i b => (a.position i).fields b

def run := template.plug a.wire

theorem cost {t : ℕ} (h : ∀ j, (a.wire j).weight ≤ t) :
    a.run.width ≤ (t+1)*template.width := ImpactExpr.width_plug _ _ h

variable (ρ : I → ℤ) {m : ℕ} {t : TransferCoins m}

theorem shape_aligned (h : a.slot.Aligned ρ t) :
    shape.Aligned (Expr.transfer a.wire ρ) t := by
  constructor <;> simp only [shape,input,Natural.value_ofTerm,Expr.eval_var,Expr.transfer,wire,
    Natural.read,Int.toNat_natCast] <;>
    first | exact h.cutoff | exact h.shells | exact h.width | exact h.capacity |
      exact h.shell | exact h.slot | exact h.radius

theorem correct (h : a.slot.Aligned ρ t) (s : ℕ) (hi : a.inv.value ρ = (invPiSample s).down) :
    a.run.Matches ρ
      ((a.slot.geometry.read ρ).impact (a.slot.κ.value ρ) (a.slot.w.value ρ) (a.slot.bound.value ρ)
        (decide (a.slot.filtering.holds ρ)) (Polar.flux s (a.beta.value ρ) (a.charge.value ρ)
          (fun i => (a.position i).value ρ)) t) := by
  rw [run,ImpactExpr.matches_plug]
  let r := Expr.transfer a.wire ρ
  have hv (j : Bool → Field) (p : Fraction I) (e : ∀ b, a.wire (j b) = p.fields b) :
      (ratio j).value r = p.value ρ := Fraction.load_transfer _ _ _ _ e
  have hπ := (hv .inv a.inv (fun _ => rfl)).trans hi
  have he := (a.shape_aligned ρ h).run _ (ratio .beta) (ratio .charge)
    (fun i => ratio (.position i)) s hπ
  have hκ : shape.κ.value r = a.slot.κ.value ρ := hv .κ _ (fun _ => rfl)
  have hw : shape.w.value r = a.slot.w.value ρ := hv .w _ (fun _ => rfl)
  have hb : shape.bound.value r = a.slot.bound.value ρ := hv .bound _ (fun _ => rfl)
  have hy (i : Fin 3) := hv (.position i) (a.position i) (fun _ => rfl)
  rw [hκ,hw,hb,hv .beta a.beta (fun _ => rfl),hv .charge a.charge (fun _ => rfl)] at he
  have hy' : (fun i => (ratio (.position i)).value r) = (fun i => (a.position i).value ρ) :=
    funext hy
  erw [hy'] at he
  exact he

end Attempt
end CoulombDynamics.Leaf
