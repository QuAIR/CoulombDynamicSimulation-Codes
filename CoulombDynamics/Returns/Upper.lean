module

public import CoulombDynamics.Returns.Routine
public import CoulombDynamics.Returns.Lower

/-!
# Uniform and nonuniform schedules from the final-time bound
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Returns

open Execution Fermion Model

variable {n m g C K w : ℕ} {P : Parameters} {h ε G : ℝ} {r : Overhead}
    {b : Picture} {gaps : List ℝ}

theorem upper_from_final (hs : FinalTime.FermionBound g C r)
    (hn : 1 ≤ n) (hm : 1 ≤ m) (ha : P.Admissible n C)
    (b : Picture) (he : 0 < ε) (he' : ε < 1/2) (gaps : List ℝ)
    (hk : 1 ≤ gaps.length) (pos : ∀ x ∈ gaps, 0 < x) :
    let j := outputLog n m gaps.sum ε gaps.length
    Achieves P n m g b ε gaps (r j) (returnBound (overhead r j) n m gaps.length P gaps.sum) := by
  have hT : 0 ≤ gaps.sum := List.sum_nonneg (fun x hx => (pos x hx).le)
  obtain ⟨hd,hd'⟩ := per_cut hk he he'
  have hL := outputLog_sufficient n m hT he hk
  exact (intervals hs b hn hm ha hd hd' hL).achieves gaps pos le_rfl hd.le
    (by rw [mul_div_cancel₀ _ (by positivity : (gaps.length:ℝ) ≠ 0)])

theorem upper_uniform (hs : FinalTime.FermionBound g C r)
    (hn : 1 ≤ n) (hm : 1 ≤ m) (ha : P.Admissible n C)
    (b : Picture) (he : 0 < ε) (he' : ε < 1/2) (hk : 1 ≤ K) (hh : 0 < h) :
    let T := (K:ℝ)*h
    let j := outputLog n m T ε K
    Achieves P n m g b ε (List.replicate K h) (r j) (returnBound (overhead r j) n m K P T) := by
  have hu := upper_from_final hs hn hm ha b he he' (List.replicate K h)
    (by simpa) (by intro x hx; obtain ⟨_,rfl⟩ := List.mem_replicate.mp hx; exact hh)
  simpa only [List.length_replicate, List.sum_replicate, nsmul_eq_mul] using hu

/-- No infimum of an empty set is used as a witness. -/
def possible (P : Parameters) (n m g : ℕ) (b : Picture) (ε : ℝ) (gaps : List ℝ) :=
  costs P n m g (RecordWires m g) (recordCode m g) b ε gaps

def optimum (P : Parameters) (n m g : ℕ) (b : Picture) (ε : ℝ) (gaps : List ℝ) : ℕ :=
  sInf (possible P n m g b ε gaps)

theorem Achieves.minimum (h : Achieves P n m g b ε gaps w G) :
    optimum P n m g b ε gaps ∈ possible P n m g b ε gaps ∧
    (optimum P n m g b ε gaps : ℝ) ≤ G := by
  obtain ⟨l,hl,_,hr,hg⟩ := h
  have hm : l.word.length ∈ possible P n m g b ε gaps := ⟨w,l,hl,hr,rfl⟩
  obtain ⟨hs,hmin⟩ := minimum_attained (Set.nonempty_of_mem hm)
  exact ⟨hs,(Nat.cast_le.mpr (hmin _ hm)).trans hg⟩

theorem Achieves.minimum_floor {L d : ℝ}
    (h : Achieves P n m g b ε gaps w G) (hd : 0 < d) (hd' : d ≤ L/2)
    (hg : ∀ t ∈ gaps, 0 < t ∧ t ≤ L/2)
    (hf : ∀ v : ℕ, Floor (W:=Register n m g v)
      (fun t p => AtCut (recordCode m g) p (target b P t) ε) n d L) :
    (n:ℝ)*(effective d gaps-1)/8 ≤ (optimum P n m g b ε gaps:ℝ) := by
  obtain ⟨v,l,hl,hr,hc⟩ := h.minimum.1
  have hlow := (hf v).irregular hd hd' hr (by rwa [hl])
  rwa [hl,hc] at hlow

theorem tight_bound (P : Parameters) (a K : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hh : h ≤ algorithm n (P.cutoff m)) :
    returnBound a n m K P (K*h) ≤ 2*(a:ℝ)*n*K := by
  have hu : h*rate n m P ≤ 1 := (le_div_iff₀ (rate_pos hn hm P)).mp hh
  unfold returnBound
  have h₁ := mul_le_mul_of_nonneg_left hu (by positivity : (0:ℝ) ≤ K)
  calc
    _ ≤ (a:ℝ)*n*((K:ℝ)+K) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith
    _ = _ := by ring

end CoulombDynamics.Returns
