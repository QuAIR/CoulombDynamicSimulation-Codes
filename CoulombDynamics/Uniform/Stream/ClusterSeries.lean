module

public import CoulombDynamics.Returns.Streaming.Benchmark
public import CoulombDynamics.Uniform.Stream.ClockTagged

/-!
# Expanding the actual active words of the numerical clock

Each period has one active interval. Its extra gate and all delay
gates use one new clean wire. The short-time error is charged only
where that particular output is observed.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Uniform.Clock.Cluster

open Execution Model Returns Returns.Streaming FinalTime.Builder

variable {n m g w r k B : ℕ} {P : Parameters} {b : Picture}
  {e E t h a δ : ℝ} {l : Run n m g w}

def expand (a : ℝ) (r : ℕ) (l : Run n m g w) : Run n m g (w+1) :=
  l.flatMap (fun z => group z.gap a r z.gates)

theorem expand_cons (z : Segment (Register n m g w)) (l : Run n m g w) :
    expand a r (z::l) = ⟨z.gap-r*a,reserve z.gates ++ [tick n m g w]⟩ ::
      (delays n m g w a r ++ expand a r l) := by
  rw [expand,List.flatMap_cons]
  rfl

theorem series {Y : DataProgram n m g w → Prop}
    (hg : l.gaps = List.replicate k h)
    (hy : ∀ z ∈ l, Y z.gates) :
    Series h a r Y k (expand a r l) := by
  induction l generalizing k with
  | nil =>
    cases k with
    | zero => exact .nil
    | succ k => simp [List.replicate_succ] at hg
  | cons z l ih =>
    cases k with
    | zero => simp at hg
    | succ k =>
      rw [Timeline.gaps_cons,List.replicate_succ,List.cons.injEq] at hg
      rw [expand_cons,hg.1]
      exact .cons (hy z List.mem_cons_self) (ih hg.2 (fun u hu => hy u (List.mem_cons_of_mem _ hu)))

theorem along (hg : l.gaps = List.replicate k h)
    (hl : Steps (recordCode m g) b P δ t l) (ha : 0 ≤ a) (hd : 0 ≤ δ)
    (herr : e+k*δ + r*a*Returns.speed P n m g ≤ E) :
    ∀ p, Accurate P b e t p → (expand a r l).Along (Accurate P b E) t p := by
  induction l generalizing k t e with
  | nil =>
    intro p hp
    rw [expand,List.flatMap_nil,Timeline.along_nil]
    apply hp.weaken
    exact ((le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg k) hd)).trans
      (le_add_of_nonneg_right (mul_nonneg (by positivity) (speed_nonneg P n m g)))).trans herr
  | cons z l ih =>
    cases k with
    | zero => simp at hg
    | succ k =>
      rw [Timeline.gaps_cons,List.replicate_succ,List.cons.injEq] at hg
      rw [Returns.Steps] at hl
      push_cast at herr
      intro p hp
      rw [expand_cons,Timeline.along_cons]
      constructor
      · apply hp.weaken
        have hx := mul_nonneg (show 0 ≤ (r:ℝ)*a by positivity) (speed_nonneg P n m g)
        nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) hd]
      change Timeline.Along _ (t+(z.gap-r*a)) (p ++ (reserve z.gates ++ [tick n m g w])) _
      rw [← add_sub_assoc]
      exact delays_along (hp.advance hl.1) ha
        (by nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) hd])
        (ih hg.2 hl.2 (by linarith))

theorem gates (hg : l.gaps = List.replicate k h)
    (hl : ∀ z ∈ l, (z.gates.length:ℝ) ≤ gateBound B n m P z.gap) :
    (expand a r l).gaps = repeatBlock (cluster h a r) k ∧
    (∀ z ∈ expand a r l, 1 ≤ z.gates.length) ∧
    ((expand a r l).word.length:ℝ) ≤ returnBound B n m k P (k*h) + k*((r:ℝ)+1) := by
  induction l generalizing k with
  | nil =>
    cases k with
    | zero => exact ⟨rfl,by simp [expand],by simp [expand,returnBound]⟩
    | succ k => simp [List.replicate_succ] at hg
  | cons z l ih =>
    cases k with
    | zero => simp at hg
    | succ k =>
      rw [Timeline.gaps_cons,List.replicate_succ,List.cons.injEq] at hg
      obtain ⟨hg',hpos,hcost⟩ := ih hg.2 (fun u hu => hl u (List.mem_cons_of_mem _ hu))
      rw [expand_cons,hg.1]
      refine ⟨?_,?_,?_⟩
      · rw [Timeline.gaps_cons,Timeline.gaps_append,delays_gaps,hg',repeatBlock]
        rfl
      · intro y hy
        rw [List.mem_cons,List.mem_append] at hy
        rcases hy with rfl|hy|hy
        · simp
        · exact delays_nonempty _ _ _ _ _ _ _ hy
        exact hpos _ hy
      have hc := hl z List.mem_cons_self
      rw [hg.1] at hc
      simp only [Timeline.word_cons,Timeline.word_append,List.length_append,delays_length,
        reserve_length,List.length_singleton]
      unfold returnBound at hcost ⊢
      push_cast
      unfold gateBound at hc
      linarith

end CoulombDynamics.Uniform.Clock.Cluster
