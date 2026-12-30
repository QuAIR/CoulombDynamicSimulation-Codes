module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Endpoints.TableCost
public import CoulombDynamics.Workspace.DepositStream

/-!
# Converting a solved full table into a clean step on the data
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.FinalTime.Full

open Model Execution CoulombDynamics.Frame

open CoulombDynamics.Partition CoulombDynamics.Partition.ColorWord Matrix
open scoped Matrix.Norms.L2Operator

open Workspace.Deposit
open scoped Classical
set_option synthInstance.maxSize 2048

variable {n m g N Q C q : ℕ} {σ : Type} {u : Overhead}
  {ξ t a δ : ℝ} {F : GeneratorTable n m g σ}

abbrev Extra (g Q N : ℕ) (u : Overhead) := Fin (2*N*u (treeBits g Q))

def scheduleRate (C g : ℕ) (u : Overhead) : Overhead := 20*(factor C g u+1)

theorem tree_work (C g Q : ℕ) (u : Overhead) :
    (2*(2+3*C)+1)*u (treeBits g Q) ≤ factor C g u Q := by
  have h₁ : u (treeBits g Q) ≤ packet g u Q := (Nat.le_add_right _ 8).trans (packet_ge _ _ _)
  change _ ≤ 1+(2+3*C)*(16*packet g u Q)
  apply le_trans _ (Nat.le_add_left _ _)
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul (by omega) h₁

def Realization {V : Type} (D : Window.System n m g N (rowBits Q) σ V)
    (j : Fin N ≃ V) (u : Overhead) (δ : ℝ) : Prop :=
  ∃ p : Program (Bus N (rowBits Q) m g (Extra g Q N u)),
    Program.Printable (u (treeBits g Q)) p ∧ Nonempty (Uniform.Walk (2*N) (u (treeBits g Q)) (u (treeBits g Q)) p) ∧
    p.length ≤ 2*N*u (treeBits g Q) ∧
    RunsIn p (3^(treeDepth Q N+1)*u (treeBits g Q)) ∧
    ‖Program.eval p * encode (input D j _) -
      encode (input D j _) * D.target (root j) δ‖ ≤
        (u (treeBits g Q):ℝ) * (N:ℝ)^2 * Real.exp (-(Q:ℝ)/4)

theorem width_le {W : ℕ} (hs : N ≤ (2+3*C)*n)
    (hw : W ≤ 2*N*packet g u Q) : W ≤ n*factor C g u Q := by
  apply hw.trans
  apply le_trans _ (perElectron.total (u:=16*packet g u) (Q:=Q) hs)
  change 2*N*packet g u Q ≤ N*(16*packet g u Q)
  rw [Nat.mul_comm 2,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by decide))

theorem data_le (u : Overhead) (hm : m ≤ 2^Q) :
    Fintype.card (RecordWires m g) ≤ packet g u Q := by
  obtain ⟨hQ,hg,_⟩ := treeBits_big g Q
  have h₁ := record_width (hm.trans (Nat.pow_le_pow_right (by decide) hQ))
    (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) hg))
  rw [packet,Overhead.plus_eval,Overhead.subst_apply]
  change _ ≤ 64*(treeBits g Q+1)+u (treeBits g Q)
  omega

theorem physical_output {W : Type} [Fintype W] [Address W] [DecidableEq W]
    {U : Op n m g} {e : Config n m g ↪ Bits W} {p : Program W}
    (x₀ : Config n m g) (f : Data n (RecordWires m g) ↪ W)
    (hin : ∀ x, e x ∘ f = records n (recordCode m g) x)
    (hout : ∀ x, rest f (e x) = rest f (e x₀))
    (hN : 1 ≤ N) (hn : n ≤ N) (hs : N ≤ (2+3*C)*n) (hm : m ≤ 2^Q)
    (hw : Fintype.card W ≤ 2*N*packet g u Q)
    (hsrc : Program.Printable (u (treeBits g Q)) p) (x : Uniform.Walk (2*N) (u (treeBits g Q)) (u (treeBits g Q)) p)
    (hl : p.length ≤ 2*N*u (treeBits g Q))
    (hd : RunsIn p (3^(treeDepth Q N+1)*u (treeBits g Q)))
    (hc : Clean e (fun _ => True) p U
      ((u (treeBits g Q):ℝ)*(N:ℝ)^2*Real.exp (-(Q:ℝ)/4))) :
    Scheduled Labelled U (segmentError (factor C g u) Q N)
      (n*factor C g u Q) ((n:ℝ)*factor C g u Q) (Mode.full.levels C n Q*factor C g u Q)
      n (scheduleRate C g u Q) := by
  have hg := table_length hn hs hw (data_le u hm) hl
  have h₁ := hc.weaken (table_error C hN)
  have hn' : 2*N ≤ 2*(2+3*C)*n := by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ hs
  have hx := (x.scale hn').mono le_rfl (tree_work C g Q u)
    ((Nat.le_add_right _ _).trans (factor_ge g C Q u))
  have h₂ := stream_table (e:=e) (p:=p) (G:=(n:ℝ)*factor C g u Q) x₀ f hin hout
    h₁ hd (width_le hs hw) (by exact_mod_cast hg) (width_le hs hw)
      (hsrc.mono ((Nat.le_add_right _ _).trans (factor_ge g C Q u))) hx
  exact h₂.mono le_rfl le_rfl le_rfl (table_depth hs) le_rfl le_rfl

theorem physical_target {V : Type} {w : ℕ} {A : Type} [Fintype A] [DecidableEq A] {ε : ℝ}
    (D : Window.System n m g N w σ V) (j : Fin N ≃ V)
    {p : Program (Bus N w m g A)}
    (h : Clean (input D j A) (fun _ => True) p (D.target (root j) δ) ε) :
    Clean (loadAt D j A) (fun _ => True) p (path (roster j.toEmbedding 1 D.G) δ) ε := by
  exact Clean.reindex (restrictAll D j) h (target_apply D j δ)

theorem realize_clean {V : Type} (D : Window.System n m g N (rowBits Q) σ V) (j : Fin N ≃ V)
    (h : Realization (Q:=Q) D j u δ) :
    ∃ p : Program (Bus N (rowBits Q) m g (Extra g Q N u)),
      Program.Printable (u (treeBits g Q)) p ∧ Nonempty (Uniform.Walk (2*N) (u (treeBits g Q)) (u (treeBits g Q)) p) ∧
      p.length ≤ 2*N*u (treeBits g Q) ∧
      RunsIn p (3^(treeDepth Q N+1)*u (treeBits g Q)) ∧
      Clean (loadAt D j _) (fun _ => True) p (path (roster j.toEmbedding 1 D.G) δ)
        ((u (treeBits g Q):ℝ)*(N:ℝ)^2*Real.exp (-(Q:ℝ)/4)) := by
  obtain ⟨p,hsrc,hx,hl,hd,hc⟩ := h
  exact ⟨p,hsrc,hx,hl,hd,physical_target D j (p:=p) (δ:=δ) (Clean.of_operator hc)⟩

theorem realize [Fintype σ] (x₀ : Config n m g)
    (D : Window.System n m g N (rowBits Q) σ (Label n σ)) (j : Fin N ≃ Label n σ)
    (hN : 1 ≤ N) (hn : n ≤ N) (hs : N ≤ (2+3*C)*n) (hm : m ≤ 2^Q)
    (hF : Dense (2*N) q ξ t F) (hf : Flow (generator F))
    (hd : D.G = shiftTable F a) (he : Single D) (hp : Realization (Q:=Q) D j u δ) :
    Scheduled Labelled (Frame.ordered (Leaf.affine (generator F) a δ) 1) (segmentError (factor C g u) Q N)
      (n*factor C g u Q) ((n:ℝ)*factor C g u Q) (Mode.full.levels C n Q*factor C g u Q)
      n (scheduleRate C g u Q) := by
  obtain ⟨p,hsrc,⟨x⟩,hl,hdp,hc'⟩ := realize_clean D j hp
  rw [hd,root_path hF j hf] at hc'
  exact physical_output (e:=loadAt D j (Extra g Q N u)) (p:=p) (u:=u) x₀
    (ports j (Extra g Q N u) (rowBits Q) m g)
    (ports_read D j _ he) (fun x => ports_outside D j _ he x x₀)
    hN hn hs hm (bus_cost (g:=g) N u hm) hsrc x hl hdp hc'

end CoulombDynamics.FinalTime.Full
