module

public import CoulombDynamics.Endpoints.RootPorts
public import CoulombDynamics.Partition.CatalogSolver
public import CoulombDynamics.Uniform.SourceIndex

/-!
# A concrete catalogue of all electrons and split sources
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.FinalTime.Full

open Model Execution CoulombDynamics.Frame

open CoulombDynamics.Partition CoulombDynamics.Partition.ColorWord Matrix
open scoped Matrix.Norms.L2Operator

open CoulombDynamics.Uniform
open scoped Classical
set_option synthInstance.maxSize 2048

variable {n m g N q b Q w : ℕ} {σ : Type} {p : Parameters} {T u δ : ℝ}

def simple (hn : 1 ≤ n) : Leaf.Catalog (Label n σ) (Label n σ) :=
  Leaf.Catalog.single (.inl ⟨0,hn⟩)

def blank (m : ℕ) (hg : 1 ≤ g) : Record m g := (fun _ => 0, ⟨0,hg⟩)

variable (z : Stage) (r : ScalarSample p T b) (h : 0 < r.beta)
  (hn : 1 ≤ n) (hm : 1 ≤ m) (hg : 1 ≤ g) (hq : 1 ≤ q)

def index (n : ℕ) : Label n r.Replica ↪ Fin (2*r.records n) :=
  (labelOrder r n).toEmbedding.trans (Fin.castLEEmb (Nat.le_mul_of_pos_left _ (by decide)))

def system (u : ℝ) (w : ℕ) :
    Window.System n m g (r.records n) w r.Replica (Label n r.Replica) :=
  Window.systemOf (simple hn) (index r n) (Leaf.Source.src r w) (blank m hg)
    (smooth (z.dense r h g hn hm hq) u) (recorded (z.dense r h g hn hm hq) u)

theorem single_system (u : ℝ) (w : ℕ) : Single (system z r h hn hm hg hq u w) := by
  intro v i
  rfl

theorem valid_system (hu : Leaf.Interval (z.span r h n m q) u δ) (Q w : ℕ) :
    (system z r h hn hm hg hq u w).Valid (root (labelOrder r n).symm) Q (q+1) (1/256) δ :=
  valid _ (le_trans (by decide) (r.coarse.size_lower hn)) (z.dense r h g hn hm hq)
    (by norm_num) hu rfl _

theorem simple_cluster [Fintype σ] [DecidableEq σ] (F : GeneratorTable n m g σ)
    (s : Partition.Edge (Label n σ)) (t : ℝ) :
    Leaf.cluster (simple hn).pack s.val F t = F s.val t := by
  simp [Leaf.cluster,simple,Leaf.Catalog.single,Finset.sum_filter]

end CoulombDynamics.FinalTime.Full
