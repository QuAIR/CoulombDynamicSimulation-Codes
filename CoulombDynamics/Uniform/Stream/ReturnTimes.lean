module

public import CoulombDynamics.Uniform.Stream.Accounting
public import CoulombDynamics.Returns.Streaming.Output

/-!
# Dispatch resources for prescribed outputs

Each timeline comes with two generators. The ordinary stream emits
gates. The marked stream emits gates and one delimiter for each cut.
In both generators an outer `none` records a control step, so a cut
marker is the distinct value `some none`.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Returns.Streaming

open Model Execution FinalTime.Builder CoulombDynamics.Uniform
open FinalTime (Instance gateExponent operationError)

variable {n m g C w L K : ℕ} {P : Parameters} {T ε δ : ℝ} {b : Picture}
    {gaps : List ℝ} {r s : Overhead} {l : Run n m g w}

def plainRate (s : Overhead) : Overhead := 2*s+1

def delimiterRate (s : Overhead) : Overhead := 2*(s+3)+1

def Traffic (P : Parameters) (K : ℕ) (T : ℝ) (r s : Overhead) (L : ℕ)
    (l : Run n m g w) :=
  let v := volume (K*n) (returnBound (r L) n m K P T)
  let run := plainRate s
  let cut := delimiterRate s
  Walk.Streamed l.word v (run L) (stackPrice r run L) (returnBound (Walk.price r run L) n m K P T) ∧
  Walk.Streamed (marked l) v (cut L) (stackPrice r cut L) (returnBound (Walk.price r cut L) n m K P T)

theorem size_bounds (hi : Instance P n m C T ε) (hL : budgetLog n m T ε ≤ L)
    (hK : K ≤ 2^L) (r : Overhead) :
    K*n ≤ 2^gateExponent r L ∧ returnBound (r L) n m K P T ≤ (2:ℝ)^gateExponent r L := by
  have hn : n ≤ 2^L := (show n ≤ 2^budgetLog n m T ε by
    exact_mod_cast hi.scale.1).trans (Nat.pow_le_pow_right (by decide) hL)
  constructor
  · refine (Nat.mul_le_mul hK hn).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold gateExponent; nlinarith)
  have ht := hi.time
  have hv := rate_nonneg n m P
  refine le_trans ?_ (FinalTime.return_exponent hi r hL (by exact_mod_cast hK : (K:ℝ) ≤ 2^L))
  exact le_mul_of_one_le_left (by unfold returnBound; positivity) (by exact_mod_cast hi.electrons)

theorem load_bound (hi : Instance P n m C T ε) (hk : 1 ≤ K) (r s : Overhead) (L : ℕ) :
    ((volume (K*n) (returnBound (r L) n m K P T)+1:ℕ):ℝ) * Walk.unitLoad s L ≤
      returnBound (Walk.price r s L) n m K P T := by
  let X := (n:ℝ) * ((K:ℝ) + T*rate n m P)
  have hx : ((K*n:ℕ):ℝ) ≤ X := by
    rw [Nat.cast_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
      (mul_nonneg hi.time (rate_nonneg _ _ _))) (Nat.cast_nonneg _)
  refine (Walk.amortize (L:=L) (f:=r) (Nat.mul_pos hk hi.electrons) hx
    (by unfold X returnBound; ring) s).trans_eq ?_
  unfold X returnBound
  ring

theorem Emit.traffic (h : Emit n K (returnBound (r L) n m K P T) (s L) l)
    (hi : Instance P n m C T ε) (hL : budgetLog n m T ε ≤ L)
    (hk : 1 ≤ K) (hK : K ≤ 2^L) :
    Traffic P K T r s L l := by
  have hl : 1 ≤ L := le_trans (by have := budgetLog_min n m T ε; omega) hL
  obtain ⟨hn,hg⟩ := size_bounds hi hL hK r
  obtain ⟨⟨x⟩,⟨y⟩⟩ := h
  exact ⟨⟨x,Walk.account (s:=plainRate s) x hl hn hg (load_bound hi hk r _ L)⟩,
    ⟨y,Walk.account (s:=delimiterRate s) y hl hn hg (load_bound hi hk r _ L)⟩⟩

def StreamImplementation (P : Parameters) (n m g : ℕ) (b : Picture) (ε δ : ℝ)
    (gaps : List ℝ) (w : ℕ) (r s : Overhead) (L : ℕ) :=
  let G := returnBound (r L) n m gaps.length P gaps.sum
  ∃ l : Run n m g w,
    RunSpec P b ε gaps G l ∧ Reserved P b ε δ (s L) l ∧ Traffic P gaps.length gaps.sum r s L l ∧
    ∀ a : Approximation δ, RunSpec P b ε gaps G (Timeline.replace a l) ∧
      Traffic P gaps.length gaps.sum r s L (Timeline.replace a l)

theorem Implements.streamed
    (h : Implements P n m g b ε δ gaps w
      (returnBound (r L) n m gaps.length P gaps.sum) (s L))
    (hi : Instance P n m C gaps.sum ε) (hL : budgetLog n m gaps.sum ε ≤ L)
    (hk : 1 ≤ gaps.length) (hK : gaps.length ≤ 2^L) :
    StreamImplementation P n m g b ε δ gaps w r s L := by
  obtain ⟨l,hl,hsrc,he,hr⟩ := h
  exact ⟨l,hl,hsrc,he.traffic hi hL hk hK,fun a => ⟨(hr a).1,(hr a).2.traffic hi hL hk hK⟩⟩

theorem output_stream (hs : FermionFamily g C r)
    (hn : 1 ≤ n) (hm : 1 ≤ m) (ha : P.Admissible n C)
    (b : Picture) (he : 0 < ε) (he' : ε < 1/2) (gaps : List ℝ)
    (hk : 1 ≤ gaps.length) (pos : ∀ x ∈ gaps, 0 < x) :
    let L := outputLog n m gaps.sum (ε/2) gaps.length
    StreamImplementation P n m g b ε (operationError (overhead r) L) gaps (r L)
      (overhead r) (charge r) L := by
  have ht : 0 ≤ gaps.sum := List.sum_nonneg fun x hx => (pos x hx).le
  have hi : Instance P n m C gaps.sum ε := ⟨ha,hn,hm,ht,he,he'⟩
  have hL : budgetLog n m gaps.sum ε ≤ outputLog n m gaps.sum (ε/2) gaps.length :=
    (log_mono _ _ ht le_rfl (by positivity) (by linarith : ε/2 ≤ ε)).trans
      (by unfold outputLog; omega)
  exact (implementations hs hn hm ha b he he' gaps hk pos).streamed hi hL hk
    ((Nat.le_pow_clog (b:=2) (by decide) _).trans
      (Nat.pow_le_pow_right (by decide) (by unfold outputLog; omega)))

theorem repeated_stream (hs : FermionFamily g C r)
    (hn : 1 ≤ n) (hm : 1 ≤ m) (ha : P.Admissible n C)
    (b : Picture) (he : 0 < ε) (he' : ε < 1/2) (hk : 1 ≤ K) {h : ℝ} (hh : 0 < h) :
    let L := outputLog n m ((K:ℝ)*h) (ε/2) K
    StreamImplementation P n m g b ε (operationError (overhead r) L) (List.replicate K h)
      (r L) (overhead r) (charge r) L := by
  simpa only [List.length_replicate,List.sum_replicate,nsmul_eq_mul] using
    output_stream hs hn hm ha b he he' (List.replicate K h)
      (by simpa) (by intro x hx; obtain ⟨_,rfl⟩ := List.mem_replicate.mp hx; exact hh)

end CoulombDynamics.Returns.Streaming
