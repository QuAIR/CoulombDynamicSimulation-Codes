module

public import CoulombDynamics.Endpoints.Returns
public import CoulombDynamics.Returns.Realized

/-!
# Optimal cost compared with the exact word read from a finite encoding
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Returns

open Execution Fermion Model

open Streaming
open FinalTime (operationBits)

universe u

variable {g : ℕ}

/-- In the matching window, one finite word works for every cut.
The inequality compares the minimum to the length of this word even
after independent edits. Its workspace is fixed before the edits. -/
theorem matchingWord (hg : 1 ≤ g) (C : ℕ) :
    ∃ (c ε₀ : ℝ) (n₀ : ℕ) (r : Overhead), LowerRange g C c ε₀ n₀ ∧
    ∀ {n m K : ℕ} {P : Parameters} {ε h : ℝ}, n₀ ≤ n → 1 ≤ m → 2*n ≤ g*modes m →
      P.Admissible n C → ∀ b : Picture, 0 < ε → ε ≤ ε₀ → 1 ≤ K →
      detection n (P.cutoff m) ≤ h → h ≤ algorithm n (P.cutoff m) →
        let L := outputLog n m (K*h) (ε/2) K
        let a := operationBits (overhead r) L+1
        let gaps := List.replicate K h
        let cost := optimum P n m g b ε gaps
        cost ∈ possible P n m g b ε gaps ∧ n*K ≤ 4*cost ∧
        ∃ k : Run n m g (r L), Encoded a (charge r L) k ∧
          RunSpec P b ε gaps (returnBound (overhead r L) n m K P (K*h)) k ∧
          EveryCut.{u} (recordCode m g) b P ε K h k ∧
          ∀ l, Edits (Frame.unitError a) k l →
          RunSpec P b ε gaps (returnBound (overhead r L) n m K P (K*h)) l ∧
          EveryCut.{u} (recordCode m g) b P ε K h l ∧
          (∀ z ∈ l, n ≤ 4*z.gates.length) ∧
          cost ≤ l.word.length ∧ (l.word.length:ℝ) ≤ 2*(overhead r L:ℝ)*n*K := by
  obtain ⟨c,ε₀,n₀,hr⟩ := lowerRange_exists g C hg
  obtain ⟨r,hu⟩ := upper hg C
  refine ⟨c,ε₀,n₀,r,hr,?_⟩
  intro n m K P ε h hn hm hp ha b he ht hk hd hh L a gaps cost
  have hn' : 1 ≤ n := (Nat.le_succ _).trans (hr.2.2.2.1.trans hn)
  obtain ⟨hd',_,hL,_⟩ := hr.2.2.2.2 _ _ hn hm hp P ha
  have hl : h ≤ c*P.side/n := by linarith
  have hq := hu hn' hm ha b he (ht.trans_lt hr.2.2.1) hk (hd'.trans_le hd)
  obtain ⟨k,hk',hx,hc₀,hed⟩ := Streaming.FiniteProgram.every_cut.{u} hq
  refine ⟨hx.attainable.2.1,(hx.uniform hr hn hm hp ha he.le ht hd hl).2.1,k,hk',hx,hc₀,?_⟩
  intro l hedge
  obtain ⟨hy,hc⟩ := hed l hedge
  obtain ⟨hz,_,hmin,hmax⟩ := hy.uniform hr hn hm hp ha he.le ht hd hl
  exact ⟨hy,hc,hz,hmin,hmax.trans (tight_bound _ _ _ hn' hm hh)⟩

/-- The same statement for an irregular list uses its effective count
for the lower estimate. The circuit retains every requested cut. -/
theorem irregularWord (hg : 1 ≤ g) (C : ℕ) :
    ∃ (c ε₀ : ℝ) (n₀ : ℕ) (r : Overhead), LowerRange g C c ε₀ n₀ ∧
    ∀ {n m : ℕ} {P : Parameters} {ε : ℝ}, n₀ ≤ n → 1 ≤ m → 2*n ≤ g*modes m →
      P.Admissible n C → ∀ b : Picture, 0 < ε → ε ≤ ε₀ →
      ∀ gaps : List ℝ, 1 ≤ gaps.length → (∀ h ∈ gaps, 0 < h ∧ h ≤ c*P.side/(2*n)) →
        let L := outputLog n m gaps.sum (ε/2) gaps.length
        let a := operationBits (overhead r) L+1
        let G := returnBound (overhead r L) n m gaps.length P gaps.sum
        let cost := optimum P n m g b ε gaps
        cost ∈ possible P n m g b ε gaps ∧
        (n:ℝ)*(effective (detection n (P.cutoff m)) gaps-1)/8 ≤ (cost:ℝ) ∧
        ∃ k : Run n m g (r L), Encoded a (charge r L) k ∧ RunSpec P b ε gaps G k ∧
          ∀ l, Edits (Frame.unitError a) k l →
            RunSpec P b ε gaps G l ∧ cost ≤ l.word.length ∧ (l.word.length:ℝ) ≤ G := by
  obtain ⟨c,ε₀,n₀,hr⟩ := lowerRange_exists g C hg
  obtain ⟨r,hu⟩ := irregularUpper hg C
  refine ⟨c,ε₀,n₀,r,hr,?_⟩
  intro n m P ε hn hm hp ha b he ht gaps hk hg L a G cost
  have hn' : 1 ≤ n := (Nat.le_succ _).trans (hr.2.2.2.1.trans hn)
  obtain ⟨_,_,_,k,_,hk',_,hx,hed⟩ :=
    hu hn' hm ha b he (ht.trans_lt hr.2.2.1) gaps hk (fun t h => (hg t h).1)
  refine ⟨hx.attainable.2.1,(hx.irregular hr hn hm hp ha he.le ht hg).1,k,hk',hx,?_⟩
  intro l hedge
  exact ⟨hed l hedge,(hed l hedge).attainable.2.2⟩

end CoulombDynamics.Returns
