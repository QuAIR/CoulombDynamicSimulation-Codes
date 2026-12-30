module

public import CoulombDynamics.Endpoints.Lower

/-!
# Lower bounds for the explicit Fourier Hamiltonian

We order the sum by nonzero transfers and write the pair term as a
product of two truncated shifts. The cut condition tests the marginal
on the original record wires. A single set of constants controls both
individual intervals and arbitrary lists of gaps.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
open Matrix
open CoulombDynamics.Model
open CoulombDynamics.Frame (cube)

namespace CoulombDynamics.Fermion
variable {m g W : ℕ} {p : Parameters} {o u w v : Lattice} {s : Fin g} {t : ℝ}

/-- The exchange matrix element per Fourier transfer in the packet proof. -/
def exchangeTerm (p : Parameters) (t : ℝ) (x y z : Record m g → ℂ) (v : Lattice) : ℂ :=
  (weight p v : ℂ) * (transferElement p t v y z * transferElement p t (-v) x y)

theorem exchangeTerm_support {x : Record m g → ℂ}
    (hn : ‖exchangeTerm p t x (packet (box m s w W)) (packet (box m s u W)) v‖ ≠ 0) :
    v - (w - u) ∈ cube W := by
  have h : transferElement p t v (packet (box m s w W)) (packet (box m s u W)) ≠ 0 := by
    intro hz
    exact hn (by rw [exchangeTerm, hz, zero_mul, mul_zero, norm_zero])
  obtain ⟨a, b, ha, hb, _, he⟩ := transfer_nonzero h
  rw [Frame.mem_cube, Frame.boxRadius_le_iff]
  intro i
  have h₁ := (mem_box.mp (packet_mem ha)).2 i
  have h₂ := (mem_box.mp (packet_mem hb)).2 i
  rw [he, Pi.add_apply] at h₁
  simp only [Pi.sub_apply]
  omega

theorem exchangeTerm_norm (p : Parameters) (t : ℝ)
    {x y z : Record m g → ℂ} (hx : mass x = 1) (hy : mass y = 1) (hz : mass z = 1)
    (v : Lattice) : ‖exchangeTerm p t x y z v‖ ≤ weight p v := by
  rw [exchangeTerm,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Frame.weight_nonneg p v)]
  apply mul_le_of_le_one_right (Frame.weight_nonneg p v)
  exact (mul_le_of_le_one_left (norm_nonneg _) (transfer_norm _ _ _ hy hz)).trans
    (transfer_norm _ _ _ hx hy)

/-- Absolute exchange estimate for the fixed packet spacing used by the detector. -/
theorem exchange_absolute (p : Parameters) (t : ℝ)
    (ho : Inside m W o) (hu : Inside m W (adjacent o W)) (hw : Inside m W w)
    (hW : 0 < W) (s : Fin g) (ha : Apart W o w) :
    ‖∑ a : Momentum (2*m), exchangeTerm p t
      (packet (box m s o W)) (packet (box m s w W))
      (packet (box m s (adjacent o W) W)) (idx a)‖ ≤ (W : ℝ) / p.side / 4194304 := by
  rw [← Frame.sum_cube]
  refine (norm_sum_le _ _).trans (exchange_count_bound p (2*m) ha hW ?_ ?_)
  · exact exchangeTerm_norm p t (packet_mass ho s hW) (packet_mass hw s hW) (packet_mass hu s hW)
  · exact fun _ hn => exchangeTerm_support hn

end CoulombDynamics.Fermion

namespace CoulombDynamics.Returns.Fourier

open scoped Matrix.Norms.L2Operator

open Execution
open scoped ComplexConjugate Classical

variable {n m g : ℕ}

def transfer (i : Fin n) (v : Lattice) : Op n m g :=
  Matrix.of fun x y =>
    if (∀ k, (x k).2 = (y k).2 ∧
      idx (x k).1 = idx (y k).1 + if k = i then v else 0) then 1 else 0

theorem transfer_eq (i : Fin n) (v : Lattice) :
    (transfer i v : Op n m g) = shift (kick i v) := by
  ext x y
  simp only [transfer,shift,Moves,kick,of_apply]
  have eq (p : Prop) (a b : Decidable p) :
      @ite ℂ p a 1 0 = @ite ℂ p b 1 0 := by rw [Subsingleton.elim a b]
  exact eq _ _ _

def pairs (v : Lattice) : Op n m g :=
  ∑ i : Fin n, ∑ j : Fin n, if i < j then transfer i v * transfer j (-v) else 0

def nuclei (P : Parameters) (v : Lattice) : Op n m g :=
  ∑ i : Fin n, ∑ a : Fin P.sources, ((P.charge a:ℂ) *
    Complex.exp (-2 * Real.pi * Complex.I *
      ((∑ k, (v k:ℝ) * P.position a k : ℝ) : ℂ))) • transfer i v

theorem pairs_sum (P : Parameters) :
    (∑ r : Momentum (2*m), (weight P (idx r):ℂ) • pairs (idx r) : Op n m g) = electron P := by
  simp only [pairs,Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : i < j
  · simp only [hij,ite_true,transfer_eq,Model.pair,pairTerm,shift_pair_factor i j hij.ne]
  · simp [hij]

theorem nuclei_sum (P : Parameters) :
    (∑ r : Momentum (2*m), (weight P (idx r):ℂ) • nuclei P (idx r) : Op n m g) =
    ∑ i : Fin n, nuclear P i := by
  simp only [nuclei,Finset.smul_sum,transfer_eq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => ?_
  rw [nuclearTerm,sourceCoeff,Finset.mul_sum,Finset.sum_smul]
  simp only [phase,mul_smul]

def physical (P : Parameters) : Op n m g :=
  diagonal (fun x : Config n m g =>
    (((2*Real.pi^2 / P.side^2) * ∑ i, Model.sq (idx (x i).1) : ℝ) : ℂ)) +
  ∑ r : Momentum (2*m) with idx r ≠ 0,
    ((1 / (Real.pi * P.side * Model.sq (idx r)) : ℝ):ℂ) • (pairs (idx r) - nuclei P (idx r))

theorem physical_eq (P : Parameters) : (physical P : Op n m g) = H P := by
  unfold physical H V
  rw [← pairs_sum,← nuclei_sum,← Finset.sum_sub_distrib]
  refine congrArg (fun x : Op n m g => A P + x) ?_
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases hr : idx r = 0
  · simp [hr]
  · simp [hr,weight,smul_sub]

def propagator (P : Parameters) (b : Picture) (t : ℝ) : Op n m g :=
  let U := NormedSpace.exp (t • ((-Complex.I) • (physical P : Op n m g)))
  match b with
  | .laboratory => U
  | .interaction => NormedSpace.exp ((-t) • ((-Complex.I) • A P)) * U

theorem propagator_eq (P : Parameters) (b : Picture) (t : ℝ) :
    (propagator P b t : Op n m g) = target b P t := by
  unfold propagator
  rw [physical_eq]
  cases b <;> rfl

def original (P : Parameters) (b : Picture) (t ε : ℝ)
    {D W : Type} [Fintype D] [DecidableEq D] [Fintype W] [DecidableEq W]
    (e : Record m g ↪ Bits D) (p : Program (Wires n D W)) : Prop :=
  ∀ ψ : Config n m g → ℂ,
    (∀ i j, i ≠ j → ∀ x, ψ (x ∘ Equiv.swap i j) = -ψ x) →
    (∑ x, conj (ψ x) * ψ x) = 1 →
      let E := encode (initial n W e)
      let keep := (Function.Embedding.inl : Data n D ↪ Wires n D W)
      traceNorm (marginal keep (Program.eval p *ᵥ (E *ᵥ ψ)) -
        marginal keep (E *ᵥ (propagator P b t *ᵥ ψ))) / 2 ≤ ε

theorem original_iff (P : Parameters) (b : Picture) (t ε : ℝ)
    {D W : Type} [Fintype D] [DecidableEq D] [Fintype W] [DecidableEq W]
    (e : Record m g ↪ Bits D) (p : Program (Wires n D W)) :
    original P b t ε e p ↔ AtCut e p (target b P t) ε := by
  simp only [original,propagator_eq]
  rfl

/-- The two cut programs are a prefix and that prefix followed by arbitrary gates.
The second assertion allows any positive gaps up to half the short-time limit. -/
theorem cut_bounds (g C : ℕ) (hg : 0 < g) :
    ∃ (c ε₀ : ℝ) (n₀ : ℕ), 0 < c ∧ 0 < ε₀ ∧ ε₀ < 1/2 ∧ 2 ≤ n₀ ∧
    ∀ n m : ℕ, n₀ ≤ n → 1 ≤ m → 2*n ≤ g*(2*m+1)^3 →
    ∀ P : Parameters, P.sources ≤ C*n → (∑ a, P.charge a) ≤ (C : ℝ)*n →
    ∀ ε : ℝ, 0 ≤ ε → ε ≤ ε₀ → ∀ b : Picture,
    ∀ (D W : Type) [Fintype D] [DecidableEq D] [Fintype W] [DecidableEq W],
    ∀ e : Record m g ↪ Bits D,
    let d := max ((n : ℝ)^(-7/6:ℝ) / (m / P.side)) ((n : ℝ)^(-8/3:ℝ))
    (∀ (t h : ℝ) (p q : Program (Wires n D W)), d ≤ h → h ≤ c*P.side/n →
      original P b t ε e p → original P b (t+h) ε e (p++q) → n ≤ 4*q.length) ∧
    (∀ l : Timeline (Wires n D W), (∀ h ∈ l.gaps, 0 < h ∧ h ≤ c*P.side/(2*n)) →
      (∀ u v, l = u++v → original P b u.elapsed ε e u.word) →
      n * ((l.gaps.map fun h => min 1 (h/d)).sum - 1) / 8 ≤ (l.word.length:ℝ)) := by
  obtain ⟨c,ε₀,n₀,hc,he,he',hn,hh⟩ := lowerRange_exists g C hg
  refine ⟨c,ε₀,n₀,hc,he,he',hn,?_⟩
  intro n m hn hm hp P hcount hsum ε hε ht b D W _ _ _ _ e
  obtain ⟨hd,hdu,hu,hfloor⟩ := hh n m hn hm hp P ⟨hcount,hsum⟩
  have hf := hfloor ε hε ht b D W e
  constructor
  · intro t h p q hd' hL hx hy
    exact hf t h p q hd' hL ((original_iff ..).mp hx) ((original_iff ..).mp hy)
  · intro l hgap hcut
    have hall : ReturnsAt e b P ε l := by
      intro u v hl
      rw [zero_add,List.nil_append]
      exact (original_iff ..).mp (hcut u v hl)
    apply hf.irregular hd (hdu.trans hu) hall
    intro h hmem
    obtain ⟨hpos,hmax⟩ := hgap h hmem
    exact ⟨hpos,hmax.trans_eq (by ring)⟩

end CoulombDynamics.Returns.Fourier
