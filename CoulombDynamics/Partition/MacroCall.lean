module

public import CoulombDynamics.Partition.MacroFrame

/-!
# Numeric call frames for a child bank

The routing descriptors occupy the first part of the local bank.
Child data begin immediately afterwards. The load/unload pair shares
a temporary register, while the recursive call has its own disjoint
scratch interval. These identities hold for every parent placement.
-/

@[expose] public section
noncomputable section

namespace CoulombDynamics.Partition.Macro

open Execution CoulombDynamics.Uniform

variable {D X Y Z U : Type} {m n warm R size : ℕ} {r : Job → Stream Line}

def base (v : Y ≃ Fin n) (a : ℕ) (y : Y) : ℕ := a + (v y).val

def entry : Y ↪ D ⊕ (X ⊕ Y) := Function.Embedding.inr.trans Function.Embedding.inr

theorem entry_side (u : X ≃ Fin m) (v : Y ≃ Fin n) (f : D → ℕ) (o : ℕ) :
    side f o (join u v) ∘ entry = base v (o + m) :=
  funext fun y => (Nat.add_assoc o m (v y).val).symm

def Part.send (u : X ≃ Fin m) (v : Y ≃ Fin n) (warm R size : ℕ)
    (load : Part (D ⊕ (X ⊕ Y))) (phase : Stream (Gate (D ⊕ (X ⊕ Y)))) : Part D where
  need := m + n + (load.need + (size + 0))
  assemble f o :=
    let g := side f o (join u v)
    let a := o + (m+n)
    let l := load.assemble g a
    let c := Plan.call ⟨warm,R,o+m,a+load.need⟩ false
    (l.append (c.append (.block (phase.map (stamp g))))).append l.flip

def Child (r : Job → Stream Line) (warm R size : ℕ)
    (v : Y ≃ Fin n) (x : Stream (Gate (Y ⊕ Z))) : Prop :=
  ∃ z : Z ≃ Fin size, ∀ a o, r ⟨warm,R,a,o⟩ = x.map (stamp (side (base v a) o z))

theorem Child.from_part {p : Part Y} {v : Y ≃ Fin n} {x : Stream (Gate (Y ⊕ Z))}
    {r' : Job → Stream Line} (hp : Links r' p x) (hsize : size = p.need)
    (hr : ∀ a o, r ⟨warm,R,a,o⟩ = (p.assemble (base v a) o).expand r') :
    Child r warm R size v x := by
  subst size
  obtain ⟨z,hz⟩ := hp
  exact ⟨z,fun a o => (hr a o).trans (hz _ _)⟩

theorem Child.send {s : Stream (Gate ((D ⊕ (X ⊕ Y)) ⊕ U))}
    {p : Part (D ⊕ (X ⊕ Y))} {v : Y ≃ Fin n} {x : Stream (Gate (Y ⊕ Z))}
    (h : Child r warm R size v x) (u : X ≃ Fin m)
    (hp : Links r p s) (phase : Stream (Gate (D ⊕ (X ⊕ Y)))) :
    let child := x.map (Gate.map
      (Function.Embedding.sumMap (entry (D:=D) (X:=X)) (Function.Embedding.refl _)))
    let branch := (child.map (Gate.map (Procedure.wires (Function.Embedding.inl (β:=Empty))))).append
      (((phase.map (Gate.map (Function.Embedding.inl (β:=Empty)))).map
        (Gate.map (Procedure.wires (Function.Embedding.inr (α:=Z))))))
    let outer := s.map (Gate.map (Procedure.wires (Function.Embedding.inl (β:=Z ⊕ Empty))))
    Links r (Part.send u v warm R size p phase)
      (((outer.append (branch.map (Gate.map (Procedure.wires (Function.Embedding.inr (α:=U)))))).append
          (outer.reverse.map Gate.inverse)).map (Gate.map (Equiv.sumAssoc D (X ⊕ Y) _).toEmbedding)) := by
  obtain ⟨z,hz⟩ := h
  have child := (Links.atom r z x).place (entry (D:=D) (X:=X))
  have stub := (hp.bracket (child.serial (Links.raw r phase))).allocate (join u v)
  obtain ⟨σ,hσ⟩ := stub
  refine ⟨σ,fun f o => ?_⟩
  refine Eq.trans ?_ (hσ f o)
  simp only [Part.send,Part.allocate,Part.bracket,Part.serial,Part.place,Part.atom,
    Part.raw,Plan.expand,entry_side,direction,Bool.false_eq_true,ite_false,hz]

end CoulombDynamics.Partition.Macro
