module

public import CoulombDynamics.Returns.Streaming.EveryCut
public import CoulombDynamics.Returns.Comparison

/-!
# The cost of a particular emitted timeline in the lower-bound circuit class
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Returns

open Execution Fermion Model

universe u

variable {n m g C K n₀ w : ℕ} {P : Parameters} {h ε c ε₀ G : ℝ} {gaps : List ℝ}
    {b : Picture} {l : Run n m g w}

namespace RunSpec

/-- Both memberships below use the same data embedding. The optimizer
is free to choose a larger workspace and to leave it entangled. -/
theorem attainable (hx : RunSpec P b ε gaps G l) :
    l.word.length ∈ possible P n m g b ε gaps ∧
    optimum P n m g b ε gaps ∈ possible P n m g b ε gaps ∧
    optimum P n m g b ε gaps ≤ l.word.length ∧ (l.word.length:ℝ) ≤ G := by
  have hk : l.word.length ∈ possible P n m g b ε gaps :=
    ⟨w,l,hx.1,hx.2.2.2.1,rfl⟩
  obtain ⟨ha,hm⟩ := minimum_attained (Set.nonempty_of_mem hk)
  exact ⟨hk,ha,hm _ hk,hx.2.1⟩

/-- Prefixes refer to physical gates of the one output word. The time
is the exact sum of the requested gaps, even if some rounded times agree. -/
theorem at_prefix (hx : RunSpec P b ε gaps G l)
    {W : Type} [Fintype W] [DecidableEq W] (j : Fin w ↪ W) (i : ℕ) :
    let x := l.expand j
    let p := Timeline.word (x.take i)
    let A := target b P (gaps.take i).sum
    x.word.length = l.word.length ∧ p ++ Timeline.word (x.drop i) = x.word ∧
    Clean (initial n W (recordCode m g)) Alternating p A ε ∧ AtCut (recordCode m g) p A ε ∧
    ∀ {R : Type u} (ψ : R → Config n m g → ℂ), (∀ r, Alternating (ψ r)) →
      HasSum (fun r => mass (ψ r)) 1 →
      let a := fun r => mass (residual (initial n W (recordCode m g)) p A (ψ r))
      Summable a ∧ (∑' r, a r) ≤ ε^2 := by
  intro x p A
  have hs : x = x.take i ++ x.drop i := (List.take_append_drop i _).symm
  have ht : Timeline.elapsed (x.take i) = (gaps.take i).sum := by
    rw [Timeline.elapsed,Timeline.gaps,List.map_take,← Timeline.gaps,
      show x.gaps = gaps from (Timeline.expanded_gaps j l).trans hx.1]
  have hc := (hx.2.2.1.more j) _ _ hs
  rw [zero_add,List.nil_append,ht] at hc
  refine ⟨?_,?_,hc,AtCut.of_clean hc (target_unitary b P _),?_⟩
  · rw [show x = l.expand j from rfl,Timeline.expanded_word,Program.length_onWires]
  · exact (Timeline.word_append _ _).symm.trans (congrArg Timeline.word hs.symm)
  intro R ψ hψ hn
  exact hc.reference ψ hψ hn

theorem uniform (hx : RunSpec P b ε (List.replicate K h) G l)
    (hr : LowerRange g C c ε₀ n₀) (hn : n₀ ≤ n) (hm : 1 ≤ m)
    (hp : 2*n ≤ g*modes m) (ha : P.Admissible n C) (he : 0 ≤ ε) (ht : ε ≤ ε₀)
    (hd : detection n (P.cutoff m) ≤ h) (hu : h ≤ c*P.side/n) :
    (∀ z ∈ l, n ≤ 4*z.gates.length) ∧
    n*K ≤ 4*optimum P n m g b ε (List.replicate K h) ∧
    optimum P n m g b ε (List.replicate K h) ≤ l.word.length ∧ (l.word.length:ℝ) ≤ G := by
  obtain ⟨_,_,_,hf⟩ := hr.2.2.2.2 n m hn hm hp P ha
  obtain ⟨_,⟨v,k,hg,hk,hcost⟩,hmin,hbill⟩ := hx.attainable
  refine ⟨((hf ε he ht b _ (Fin w) (recordCode m g)).uniform hx.2.2.2.1 hx.1 hd hu).1,
    ?_,hmin,hbill⟩
  rw [← hcost]
  exact ((hf ε he ht b _ (Fin v) (recordCode m g)).uniform hk hg hd hu).2

theorem irregular (hx : RunSpec P b ε gaps G l)
    (hr : LowerRange g C c ε₀ n₀) (hn : n₀ ≤ n) (hm : 1 ≤ m)
    (hp : 2*n ≤ g*modes m) (ha : P.Admissible n C) (he : 0 ≤ ε) (ht : ε ≤ ε₀)
    (hg : ∀ t ∈ gaps, 0 < t ∧ t ≤ c*P.side/(2*n)) :
    (n:ℝ)*(effective (detection n (P.cutoff m)) gaps-1)/8 ≤ (optimum P n m g b ε gaps:ℝ) ∧
    optimum P n m g b ε gaps ≤ l.word.length ∧ (l.word.length:ℝ) ≤ G := by
  obtain ⟨hd,h₁,h₂,hf⟩ := hr.2.2.2.2 n m hn hm hp P ha
  have h : Achieves P n m g b ε gaps w G := ⟨l,hx.1,hx.2.2.1,hx.2.2.2.1,hx.2.1⟩
  refine ⟨h.minimum_floor hd (h₁.trans h₂) ?_ ?_,hx.attainable.2.2⟩
  · intro t hmem
    exact ⟨(hg t hmem).1,(hg t hmem).2.trans_eq (by ring)⟩
  exact fun v => hf ε he ht b _ (Fin v) (recordCode m g)

end RunSpec

end CoulombDynamics.Returns
