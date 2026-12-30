module

public import CoulombDynamics.Uniform.Stream.Allowance
public import CoulombDynamics.Uniform.Stream.PacedClock
public import CoulombDynamics.Uniform.Stream.ReturnTimes

/-!
# Input passes preserve every physical return
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Uniform.Preparation

open Execution Model Rotation Returns Returns.Streaming

variable {W : Type} {n m g w C K L : ℕ} {P : Parameters} {ε T G δ : ℝ}
  {mode : Picture} {gaps : List ℝ} {r : Overhead}

/-- The first row receives the input pass. The empty schedule stays empty. -/
def beforeRows (p : Program W) : Timeline W → Timeline W
  | [] => []
  | z :: l => ⟨z.gap,p ++ z.gates⟩ :: l

/-- Put the restoration pass before the last cut, leaving the earlier
cuts unchanged. No additional physical time is requested. -/
def afterRows (p : Program W) : Timeline W → Timeline W
  | [] => []
  | z :: l => ⟨z.gap,z.gates ++ if l.isEmpty then p else []⟩ :: afterRows p l

def passes (p : Program W) (l : Timeline W) : Timeline W :=
  beforeRows p (afterRows p l)

theorem after_gaps (p : Program W) (l : Timeline W) :
    (afterRows p l).gaps = l.gaps := by
  induction l with
  | nil => rfl
  | cons z l ih => rw [afterRows,Timeline.gaps_cons,ih,Timeline.gaps_cons]

theorem passes_gaps (p : Program W) (l : Timeline W) :
    (passes p l).gaps = l.gaps := by
  cases l with
  | nil => rfl
  | cons z l =>
    rw [passes,afterRows,beforeRows,Timeline.gaps_cons,after_gaps,Timeline.gaps_cons]

theorem after_word (p : Program W) (l : Timeline W) (h : l ≠ []) :
    (afterRows p l).word = l.word ++ p := by
  induction l with
  | nil => exact (h rfl).elim
  | cons z l ih =>
    rw [afterRows,Timeline.word_cons,Timeline.word_cons]
    by_cases hl : l = []
    · subst l
      simp [afterRows]
    rw [ih hl]
    cases l with
    | nil => exact (hl rfl).elim
    | cons a k => simp

theorem passes_word (p : Program W) (l : Timeline W) (h : l ≠ []) :
    (passes p l).word = p ++ l.word ++ p := by
  have h₀ : (passes p l).word = p ++ (afterRows p l).word := by
    cases l with
    | nil => exact (h rfl).elim
    | cons z l => simp only [passes,afterRows,beforeRows,Timeline.word_cons,List.append_assoc]
  rw [h₀,after_word p l h,List.append_assoc]

/-- The trailing pass starts only after all regular entries have been sent. -/
theorem after_take (p : Program W) (l : Timeline W) {i : ℕ} (hi : i < l.length) :
    (afterRows p l).take i = l.take i := by
  induction l generalizing i with
  | nil => simp at hi
  | cons z l ih =>
    cases i with
    | zero => rfl
    | succ i =>
      have h := Nat.lt_of_succ_lt_succ hi
      rw [afterRows,List.take_succ_cons,List.take_succ_cons,ih h]
      cases l with
      | nil => simp at h
      | cons a k => simp

theorem passes_take (p : Program W) (l : Timeline W) {i : ℕ} (h₀ : 0 < i) (hi : i < l.length) :
    Timeline.word ((passes p l).take i) = p ++ Timeline.word (l.take i) := by
  rw [← after_take p l hi]
  unfold passes
  have h : 0 < (afterRows p l).length := by
    rw [← Timeline.length_gaps,after_gaps,Timeline.length_gaps]
    exact lt_trans h₀ hi
  generalize afterRows p l = u at *
  cases u with
  | nil => simp at h
  | cons z l =>
    cases i with
    | zero => omega
    | succ i =>
      simp only [beforeRows,List.take_succ_cons,Timeline.word_cons,List.append_assoc]

section

variable [Fintype W] [DecidableEq W] {p : Program W}

theorem after_eval (hp : Program.eval p = 1) (l : Timeline W) (i : ℕ) :
    Program.eval (Timeline.word ((afterRows p l).take i)) =
      Program.eval (Timeline.word (l.take i)) := by
  induction l generalizing i with
  | nil => rfl
  | cons z l ih =>
    cases i with
    | zero => rfl
    | succ i =>
      simp only [afterRows,List.take_succ_cons,Timeline.word_cons,Program.eval_append,ih]
      split <;> simp [hp]

theorem passes_eval (hp : Program.eval p = 1) (l : Timeline W) (i : ℕ) :
    Program.eval (Timeline.word ((passes p l).take i)) =
      Program.eval (Timeline.word (l.take i)) := by
  apply Eq.trans _ (after_eval hp l i)
  unfold passes
  generalize afterRows p l = k
  cases k with
  | nil => rfl
  | cons z l =>
    cases i with
    | zero => rfl
    | succ i =>
      simp only [beforeRows,List.take_succ_cons,Timeline.word_cons,Program.eval_append,hp,mul_one]

end

variable {l k : Run n m g w} {p : Program (Wires n (RecordWires m g) (Fin w))}

theorem passes_clean (hp : Program.eval p = 1)
    (hc : CleanReturns (recordCode m g) mode P ε l) :
    CleanReturns (recordCode m g) mode P ε (passes p l) := by
  intro u v hu
  have hx : (passes p l).take u.length = u := by rw [hu,List.take_left]
  have he : Timeline.elapsed (l.take u.length) = u.elapsed := by
    apply congrArg List.sum
    rw [← congrArg Timeline.gaps hx]
    simp only [Timeline.gaps,List.map_take]
    rw [show (passes p l).map Returns.Segment.gap = l.map Returns.Segment.gap from passes_gaps _ _]
  have hh := hc (l.take u.length) (l.drop u.length) (List.take_append_drop _ _).symm
  rw [he,List.nil_append] at hh
  rw [List.nil_append]
  exact Paced.transport hh (by rw [← congrArg Timeline.word hx,passes_eval hp])

theorem adjust (hc : CleanReturns (recordCode m g) mode P (ε/2) l)
    (hg : l.gaps = gaps) (hl : (l.word.length:ℝ) ≤ G) (hd : 0 ≤ δ)
    (hbudget : (l.word.length:ℝ)*δ ≤ ε/4)
    (he : Edits δ l k) : RunSpec P mode ε gaps G k := by
  have hε : 0 ≤ ε := by
    have hpos : 0 ≤ (l.word.length:ℝ)*δ := by positivity
    linarith
  have hk : CleanReturns (recordCode m g) mode P ε k := by
    intro u v hu
    rw [hu] at he
    obtain ⟨x,y,hxy,hx⟩ := he.split
    have h₁ := hc x y hxy
    have h₂ : (x.word.length:ℝ) ≤ l.word.length := by
      rw [hxy,Timeline.word_append,List.length_append]
      exact_mod_cast Nat.le_add_right _ _
    have h₃ := mul_le_mul_of_nonneg_right h₂ hd
    rw [List.nil_append] at h₁
    rw [Timeline.elapsed,hx.gaps,List.nil_append]
    exact (hx.word.clean h₁).weaken (by linarith)
  exact ⟨he.gaps.trans hg,by rw [he.word.length]; exact hl,hk,hk.reduced,hk.certified⟩

/-- The billing parameter K may count periods instead of requested
cuts. The time and precision refer to the original physical instance. -/
theorem passes_spec (hi : FinalTime.Instance P n m C T ε)
    (hj : budgetLog n m T ε ≤ L) (hk : 1 ≤ K) (hK : K ≤ 2^L)
    (hl : 1 ≤ gaps.length) (hp : Program.eval p = 1) (hs : p.length = slots C n)
    (h : RunSpec P mode (ε/2) gaps (returnBound (r L) n m K P T) l) :
    let G := returnBound (reserve C r L) n m K P T
    let u := passes p l
    RunSpec P mode ε gaps G u ∧
    ∀ j, Edits (FinalTime.operationError (reserve C r) L) u j → RunSpec P mode ε gaps G j := by
  have hl' : l ≠ [] := by
    intro he
    rw [← h.1,he,Timeline.gaps_nil,List.length_nil] at hl
    omega
  have hg := (passes_gaps p l).trans h.1
  have hx : ((passes p l).word.length:ℝ) ≤ returnBound (reserve C r L) n m K P T := by
    rw [passes_word p l hl',List.length_append,List.length_append,hs,Nat.cast_add,Nat.cast_add]
    exact (add_le_add_left (add_le_add_right h.2.1 _) _).trans (returns_bound C n r hk hi.time)
  have hd : 0 ≤ FinalTime.operationError (reserve C r) L := by
    unfold FinalTime.operationError
    positivity
  have hb := FinalTime.cumulative_error hi hj (hx.trans (size_bounds hi hj hK (reserve C r)).2)
  have ht := passes_clean hp h.2.2.1
  exact ⟨adjust ht hg hx hd hb (Clock.Board.unchanged hd _),fun _ => adjust ht hg hx hd hb⟩

end CoulombDynamics.Uniform.Preparation
