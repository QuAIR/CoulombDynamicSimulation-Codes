module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Leaf.WindowEngine

/-!
# Extracting the ticketed channel from all branch estimates

Whenever the amplitude is nonzero, the computed motion agrees
with the channel. At zero amplitude the protection circuit
preserves the input exactly.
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
namespace RawScheme

variable {ι α : Type*} {I : Type} [Fintype I] [Address I] [DecidableEq I] {b s q : ℕ}
  {A : RawScheme I b} {K : Channel ι α} {E : ι × (Fin (2^s) × α) ↪ Bits I}

def Reports (A : RawScheme I b) (s q : ℕ) (K : Channel ι α)
    (E : ι × (Fin (2^s) × α) ↪ Bits I) :=
  ∀ x a, ∃ y : ι × α, ∃ v, K.Estimate s q (x,a) y v ∧ ∀ j : Fin (2^s),
    A.Displays s j.val (E (x,j,a)) (E (y.1,j,y.2)) v

theorem Reports.compiles (h : A.Reports s q K E) (hs : 8 ≤ s)
    (r : I → Bool) (f : α → α) (hf : Function.Involutive f)
    (hk : K.Retraces f) (hr : ∀ x j a, Mask.act r (E (x,j,a)) = E (x,j,f a)) :
    ∃ P : Prediction K s q, (A.protect.check s r).Compiles E P.tickets.channel := by
  choose y v hv hu using h
  let P : Prediction K s q := ⟨fun x => v x.1 x.2,fun x => (hv _ _).models⟩
  refine ⟨P,A.compiles P E hs r f hf hk hr ?_ ?_ ?_ ?_⟩
  · intro x j a hn
    rw [(hv x a).forward hn]
    exact (hu x a j).move (mt ((hv x a).models.scale_eq_zero hs).mp hn)
  · exact fun x j a => (hu x a j).enabled
  · exact fun x j a => (hu x a j).allow
  · exact fun x j a _ => (hu x a j).angle

end RawScheme
end CoulombDynamics.Leaf
