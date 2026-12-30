module

public import CoulombDynamics.Endpoints.FinalTime

/-!
# The finite word and the vector norm in the final-time statement
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.FinalTime

open Model Execution CoulombDynamics.Frame CoulombDynamics.Uniform

open Fermion Workspace.Borrow
open CoulombDynamics.Uniform.Rotation

universe u

variable {n m g w b d L : ℕ} {p : Parameters} {S : (Config n m g → ℂ) → Prop}
    {A : Op n m g} {T ε G : ℝ} {q : DataProgram n m g w} {v : Mode} {r : Overhead}

/-- The reference coordinate is not a wire of the generated circuit.
Only the zero-work sector with valid data is used on input. The residual
takes its norm on the entire output space. -/
def Performs (S : (Config n m g → ℂ) → Prop) (A : Op n m g)
    (ε G : ℝ) (d : ℕ) (q : DataProgram n m g w) : Prop :=
  (q.length:ℝ) ≤ G ∧ RunsIn q d ∧ Native.Certified (legal n m g (Fin w)) S q A ε ∧
  ∀ {R : Type u} (ψ : R → Config n m g → ℂ), (∀ i, S (ψ i)) →
    HasSum (fun i => mass (ψ i)) 1 →
    let a := fun i => mass (residual (legal n m g (Fin w)) q A (ψ i))
    Summable a ∧ Real.sqrt (∑' i, a i) ≤ ε

theorem Delivered.performs (h : Delivered S A ε G d q) (he : 0 ≤ ε) :
    Performs.{u} S A ε G d q := by
  refine ⟨h.1,h.2.1,h.2.2.2,?_⟩
  intro R ψ hψ hn
  obtain ⟨ha,hb⟩ := h.2.2.1.reference ψ hψ hn
  exact ⟨ha,Real.sqrt_le_iff.mpr ⟨he,hb⟩⟩

/-- The gate sequence reconstructed from the finite entries works as
is. An independent perturbation budget is also available at every gate. -/
def Simulation (S : (Config n m g → ℂ) → Prop) (A : Op n m g) (ε : ℝ)
    (w b : ℕ) (G : ℝ) (d : ℕ) : Prop :=
  ∃ t : List (Entry (Wires n (RecordWires m g) (Fin w)) b),
    let x := Rotation.run t
    Performs.{u} S A ε G d x ∧
      ∀ y, Execution.Pointwise (unitError b) x y → Performs.{u} S A ε G d y

theorem FiniteProgram.simulation (h : FiniteProgram S A ε w v p T r L d)
    (he : 0 ≤ ε) {G : ℝ} (heq : v.scans n * gateBound (r L) n m p T = G) :
    Simulation.{u} S A ε w ((r.slope+7)*L+3) G d := by
  obtain ⟨_,_,_,_,s,_,_,_,_,_,_,ht,hy⟩ := h
  rw [← heq,show (r.slope+7)*L+3 = operationBits r L+1 by rw [operationBits_eq]]
  exact ⟨s.map (generate (operationBits r L+1)),ht.performs he,
    fun _ hq => (hy _ hq).performs he⟩

/-- Theorem 1 with the polynomial factors, the additional qubits and
the three gate formulas visible together. Use the corresponding
finite-program theorems for the generation traces. -/
theorem simulations (g C c : ℕ) (hg : 1 ≤ g) :
    ∃ f a t s : Overhead,
    ∀ {n m : ℕ} {p : Parameters} {T ε : ℝ}, 1 ≤ n → 1 ≤ m → p.Admissible n C →
      0 ≤ T → 0 < ε → ε < 1/2 →
      let J := budgetLog n m T ε
      let L := min (n:ℝ) ((m:ℝ)/p.side)
      let G := fun r : Overhead => (r J:ℝ) * (n + T*n^2*L)
      let H := (s J:ℝ) * ((n:ℝ)^2 + T*n^3*L)
      let b := fun r : Overhead => (r.slope+7)*J+3
      let A := (lab p T : Op n m g)
      Simulation.{u} Labelled A ε (n*f J) (b f) (G f)
        ⌊(f J:ℝ) * (1+T*n*L) * depthFactor C n J⌋₊ ∧
      (∀ k, n ≤ c*k → ∀ e : Pairing n k,
         Simulation.{u} (Paired e) A ε (a J) (b a) (G a) ⌊G a⌋₊) ∧
      Simulation.{u} Alternating A ε (t J) (b t) (G t) ⌊G t⌋₊ ∧
      Simulation.{u} Labelled A ε (s J) (b s) H ⌊H⌋₊ := by
  obtain ⟨f,hf⟩ := fullTable hg C
  obtain ⟨a,ha⟩ := antisymmetricPairs hg C c
  obtain ⟨t,ht⟩ := fermions hg C
  obtain ⟨s,hs⟩ := directScan hg C
  refine ⟨f,a,t,s,?_⟩
  intro n m p T ε hn hm hp hT he he' J L G H b A
  have hi : Instance p n m C T ε := ⟨hp,hn,hm,hT,he,he'⟩
  have rate_eq : rate n m p = (n:ℝ)*L := rfl
  have eq (r : Overhead) : gateBound (r J) n m p T = G r := by
    rw [gateBound,rate_eq]
    unfold G
    ring
  have scan_eq : (n:ℝ)*gateBound (s J) n m p T = H := by
    rw [eq]
    unfold G H
    ring
  have dep : budget n m p T = 1+T*n*L := by rw [budget,rate_eq,mul_assoc]
  refine ⟨?_,?_,?_,?_⟩
  · rw [← dep,← eq f]
    exact (hf hi).simulation he.le (by simp [Mode.scans,J])
  · intro k hk e
    rw [← eq a]
    exact (ha hi hk e).simulation he.le (by simp [Mode.scans,J])
  · rw [← eq t]
    exact (ht hi).simulation he.le (by simp [Mode.scans,J])
  · rw [← scan_eq]
    exact (hs hi).simulation he.le rfl

end CoulombDynamics.FinalTime
