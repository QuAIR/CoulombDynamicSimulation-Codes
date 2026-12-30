module

public import CoulombDynamics.Uniform.Stream.TaggedBuilt
public import CoulombDynamics.Endpoints.BuiltParts

/-!
# A single short-step cursor across all equal subintervals

The loop selects one index and obtains its access function. The target
matrix, error and stack budget are those of the bounded-integer compiler.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.FinalTime

open Model Execution CoulombDynamics.Frame CoulombDynamics.Uniform Leaf

variable {R x d r n m g : ℕ} {F : ℝ → Op n m g} {ε u δ G : ℝ}
    {S : (Config n m g → ℂ) → Prop}

def simulate_parts_marked (hF : Flow F) (hS : Sector S) (hR : 0 < R)
    (hp : ∀ i : ℕ, i < R → MarkedBuilt S
      (ordered (affine F (u+i*(δ/R)) (δ/R)) 1) ε x G d n r) :
    MarkedBuilt S (ordered (affine F u δ) 1) (R*ε) x (R*G) (R*d) n (R*r+1+r+1) :=
  ⟨simulate_parts_built hF hS hR (fun i h => (hp i h).base),
    Marked.loop (n:=R) (f:=fun i => (hp i i.isLt).base.walk.code)
      (fun i => (hp i i.isLt).marked.mono (by omega))⟩

end CoulombDynamics.FinalTime
