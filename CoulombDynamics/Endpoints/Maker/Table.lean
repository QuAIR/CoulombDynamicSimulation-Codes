module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Endpoints.FullOutput
public import CoulombDynamics.Endpoints.FullSystem
public import CoulombDynamics.Workspace.MarkedDeposit

/-!
# Full-table emission and recovery from explicit labels
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.FinalTime.Full

open Model Execution CoulombDynamics.Frame

open CoulombDynamics.Partition CoulombDynamics.Partition.ColorWord Matrix
open scoped Matrix.Norms.L2Operator

open Workspace.Deposit CoulombDynamics.Uniform
open scoped Classical
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 420000

variable {n m g N Q C q : ℕ} {σ : Type} {u : Overhead}
  {ξ t a δ : ℝ} {F : GeneratorTable n m g σ}

/-- A labelled schedule with an exact gate cursor and its physical bounds. -/
structure CursorPlan (W : Type) [DecidableEq W] (n r d : ℕ) (correctly : Program W → Prop) where
  word : Program W
  walk : Uniform.Walk n r r word
  marked : Marked r walk.code
  length : word.length ≤ n*r
  depth : RunsIn word d
  correct : correctly word

abbrev Content {W : Type} [Fintype W] [DecidableEq W] (Q N : ℕ)
    (e : Config n m g ↪ Bits W) (u : Overhead) (A : Op n m g) :=
  CursorPlan W (2*N) (u (treeBits g Q))
    (3^(treeDepth Q N+1)*u (treeBits g Q)) fun p => Clean e (fun _ => True) p A
      ((u (treeBits g Q):ℝ)*(N:ℝ)^2*Real.exp (-(Q:ℝ)/4))

abbrev Plan {V : Type} (D : Window.System n m g N (rowBits Q) σ V)
    (j : Fin N ≃ V) (u : Overhead) (δ : ℝ) :=
  Content Q N (loadAt D j (Extra g Q N u)) u (path (roster j.toEmbedding 1 D.G) δ)

def marked_physical {W : Type} [Fintype W] [Address W] [DecidableEq W]
    {U : Op n m g} {e : Config n m g ↪ Bits W}
    (x₀ : Config n m g) (hz : records n (recordCode m g) x₀ = 0)
    (f : Data n (RecordWires m g) ↪ W)
    (hin : ∀ x, e x ∘ f = records n (recordCode m g) x)
    (hout : ∀ x, rest f (e x) = rest f (e x₀))
    (hN : 1 ≤ N) (hn : n ≤ N) (hs : N ≤ (2+3*C)*n) (hm : m ≤ 2^Q)
    (hw : Fintype.card W ≤ 2*N*packet g u Q)
    (plan : Content Q N e u U) :
    MarkedBuilt Labelled U (segmentError (factor C g u) Q N)
      (n*factor C g u Q) ((n:ℝ)*factor C g u Q) (Mode.full.levels C n Q*factor C g u Q)
      n (scheduleRate C g u Q) := by
  let x := plan.walk
  let p := plan.word
  let mk := plan.marked
  have hd := plan.depth
  have hsrc := (mk.labelled x).printable
  have hg := table_length hn hs hw (data_le u hm) plan.length
  have h₁ := Clean.weaken plan.correct (table_error C hN)
  have hn' : 2*N ≤ 2*(2+3*C)*n := by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ hs
  let hx := (x.scale hn').mono le_rfl (tree_work C g Q u)
    ((Nat.le_add_right _ _).trans (factor_ge g C Q u))
  let h₂ := marked_table (e:=e) (p:=p) (G:=(n:ℝ)*factor C g u Q) x₀ hz f hin hout
    h₁ hd (width_le hs hw) (by exact_mod_cast hg) (width_le hs hw)
      (hsrc.mono ((Nat.le_add_right _ _).trans (factor_ge g C Q u))) hx
      (mk.mono ((Nat.le_add_right _ _).trans (factor_ge g C Q u)))
  exact h₂.mono le_rfl le_rfl le_rfl (table_depth hs) le_rfl le_rfl

theorem blank_zero (n m : ℕ) (hg : 1 ≤ g) :
    records n (recordCode m g) (fun _ => blank m hg) = 0 := by
  funext i
  obtain ⟨i,j⟩ := i
  cases j with
  | inl j =>
    apply Fin.ext
    change (binaryCode _ (0 : Fin (2*m+1)) j.2).val = 0
    simp [binary_digit]
  | inr j =>
    apply Fin.ext
    change (binaryCode _ (⟨0,hg⟩ : Fin g) j).val = 0
    simp [binary_digit]

def realizePlan [Fintype σ] (hg : 1 ≤ g)
    (D : Window.System n m g N (rowBits Q) σ (Label n σ)) (j : Fin N ≃ Label n σ)
    (hN : 1 ≤ N) (hn : n ≤ N) (hs : N ≤ (2+3*C)*n) (hm : m ≤ 2^Q)
    (hF : Dense (2*N) q ξ t F) (hf : Flow (generator F))
    (hd : D.G = shiftTable F a) (he : Single D) (hp : Plan (Q:=Q) D j u δ) :
    MarkedBuilt Labelled (Frame.ordered (Leaf.affine (generator F) a δ) 1) (segmentError (factor C g u) Q N)
      (n*factor C g u Q) ((n:ℝ)*factor C g u Q) (Mode.full.levels C n Q*factor C g u Q)
      n (scheduleRate C g u Q) := by
  let x₀ : Config n m g := fun _ => blank m hg
  let a := marked_physical (W:=Bus N (rowBits Q) m g (Extra g Q N u))
    (e:=loadAt D j (Extra g Q N u)) (u:=u) (U:=path (roster j.toEmbedding 1 D.G) δ)
    x₀ (blank_zero n m hg) (ports j (Extra g Q N u) (rowBits Q) m g)
    (ports_read D j _ he) (fun x => ports_outside D j _ he x x₀)
    hN hn hs hm (bus_cost (g:=g) N u hm) hp
  exact a.mapTarget (by rw [hd,root_path hF j hf])

end CoulombDynamics.FinalTime.Full
