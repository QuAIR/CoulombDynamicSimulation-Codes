module

public import CoulombDynamics.Leaf.WalkSyntax

/-!
# Attaching an inverse chain to a cached term

The inverse occupies the interval immediately to the left of the
previous path. Their footprints form the combined interval.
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

variable {α σ V : Type*} {n m g s J q k j : ℕ} {pack : Label n σ → V} {t : Finset V}
  (P : Pattern α J q) (L : Lookup α pack t)

variable {d e i a : ℕ} {D c : ℝ} {F : Table (Label n σ) (Config n m g) k}
  {W U : Walk m α}

variable {P L}

theorem TableRun.combine {K : Table (Label n σ) (Config n m g) (j+1)}
    {B : ∀ w, Scaled _ (ChainCoins m J (j+1)) (c^(j+1)) (K w)}
    {C : TablePath m J D c F}
    (h : P.TableRun L W C (a+(j+1)) s)
    (g : Realizes L U (B (P.edges L a (j+1))) (P.chain a (j+1))
      (Set.Ico a (a+(j+1))) s (j+1))
    (ha : 0 < c) (hD : 0 < D) :
    P.TableRun L (U.bracket W (P.tag a)) (TablePath.combine B C ha hD) a s := by
  unfold TableRun TablePath.combine
  apply Realizes.relax
  refine Realizes.observe ?_ (P.tag_join a j k)
  apply Realizes.rename
  apply Realizes.unused
  change Realizes L _ ((B ((Fin.appendEquiv (j+1) k).symm (P.edges L a (j+1+k))).1).bracket
    (C ((Fin.appendEquiv (j+1) k).symm (P.edges L a (j+1+k))).2)) _ _ _ _
  rw [edges,fetch.split]
  have hd : ∀ l, l ∈ Set.Ico a (a+(j+1)) → l ∈ Set.Ico (a+(j+1)) (a+(j+1)+k) → False :=
    fun _ h₁ h₂ => (not_lt_of_ge h₂.1 h₁.2)
  refine (g.bracket h (P.reads_chain _ _) (P.reads_labels _ _) hd (P.tag a)).footprint ?_
  intro l hl
  simp only [Set.mem_union,Set.mem_Ico] at hl ⊢
  omega

end Pattern
end CoulombDynamics.Leaf
