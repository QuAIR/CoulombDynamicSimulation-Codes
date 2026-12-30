module

public import CoulombDynamics.Returns.Upper
public import CoulombDynamics.Endpoints.Lower

/-!
# Joint finite estimates for the minimum gate count
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Returns

open Execution Fermion Model

variable {n m g C K n₀ : ℕ} {P : Parameters} {h ε c ε₀ : ℝ} {r : Overhead}
    {b : Picture}

/-- The upper witness and the minimum over *all* admissible residual workspaces
are kept separate. The fixed data encoding is the same in both bounds. -/
def Sandwich (P : Parameters) (n m g : ℕ) (b : Picture) (ε : ℝ)
    (gaps : List ℝ) (w : ℕ) (lo hi : ℝ) : Prop :=
  Achieves P n m g b ε gaps w hi ∧
  optimum P n m g b ε gaps ∈ possible P n m g b ε gaps ∧
  lo ≤ (optimum P n m g b ε gaps:ℝ) ∧ (optimum P n m g b ε gaps:ℝ) ≤ hi

theorem Sandwich.weaken {w : ℕ} {lo lo' hi hi' : ℝ} {gaps : List ℝ}
    (h : Sandwich P n m g b ε gaps w lo hi) (hl : lo' ≤ lo) (hu : hi ≤ hi') :
    Sandwich P n m g b ε gaps w lo' hi' :=
  ⟨h.1.weaken hu, h.2.1, hl.trans h.2.2.1, h.2.2.2.trans hu⟩

theorem uniform_comparison (hs : FinalTime.FermionBound g C r) (hr : LowerRange g C c ε₀ n₀)
    (hn : n₀ ≤ n) (hm : 1 ≤ m) (hpack : 2*n ≤ g*modes m)
    (ha : P.Admissible n C) (b : Picture) (he : 0 < ε) (he' : ε ≤ ε₀) (hk : 1 ≤ K)
    (hd : detection n (P.cutoff m) ≤ h) (hu : h ≤ algorithm n (P.cutoff m)) :
    let j := outputLog n m (K*h) ε K
    Sandwich P n m g b ε (List.replicate K h) (r j)
      ((n:ℝ)*K/4) (2*(overhead r j:ℝ)*n*K) := by
  obtain ⟨_,_,he₀,hn₀,hf⟩ := hr
  obtain ⟨h₁,_,h₂,hl⟩ := hf n m hn hm hpack P ha
  have hn' : 1 ≤ n := by omega
  have hh := h₁.trans_le hd
  have ht := tight_bound P (overhead r (outputLog n m (K*h) ε K)) K hn' hm hu
  have hx := (upper_uniform hs hn' hm ha b he (he'.trans_lt he₀) hk hh).weaken ht
  refine ⟨hx,hx.minimum.1,?_,hx.minimum.2⟩
  obtain ⟨w,l,hg,hc,hk'⟩ := hx.minimum.1
  have hL : h ≤ c * P.side / n := by linarith
  have hf' := hl ε he.le he' b _ (Fin w) (recordCode m g)
  have hlow := (hf'.uniform hc hg hd hL).2
  rw [hk'] at hlow
  rw [div_le_iff₀ (by norm_num), mul_comm _ (4:ℝ)]
  exact_mod_cast hlow

theorem irregular_comparison (hs : FinalTime.FermionBound g C r)
    (hr : LowerRange g C c ε₀ n₀) (hn : n₀ ≤ n) (hm : 1 ≤ m)
    (hpack : 2*n ≤ g*modes m) (ha : P.Admissible n C)
    (b : Picture) (he : 0 < ε) (he' : ε ≤ ε₀) (gaps : List ℝ) (hk : 1 ≤ gaps.length)
    (hg : ∀ h ∈ gaps, 0 < h ∧ h ≤ c*P.side/(2*n)) :
    let j := outputLog n m gaps.sum ε gaps.length
    Sandwich P n m g b ε gaps (r j) ((n:ℝ)*(effective (detection n (P.cutoff m)) gaps-1)/8)
      (returnBound (overhead r j) n m gaps.length P gaps.sum) := by
  obtain ⟨_,_,he₀,hn₀,hf⟩ := hr
  obtain ⟨h₁,h₂,h₃,hl⟩ := hf n m hn hm hpack P ha
  have hx := upper_from_final hs (by omega : 1 ≤ n) hm ha b he (he'.trans_lt he₀)
    gaps hk (fun t h => (hg t h).1)
  refine ⟨hx,hx.minimum.1,hx.minimum_floor h₁ (h₂.trans h₃) ?_ ?_,hx.minimum.2⟩
  · intro t h
    exact ⟨(hg t h).1,(hg t h).2.trans_eq (by ring)⟩
  · exact fun w => hl ε he.le he' b _ (Fin w) (recordCode m g)

end CoulombDynamics.Returns
