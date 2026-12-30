module

public import CoulombDynamics.Returns.Idle

/-!
# One endpoint simulation for each output cluster
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Returns

open Execution Fermion Model

variable {n m g w r k B : ℕ} {P : Parameters} {b : Picture} {e E t a h T δ : ℝ}

def reserve (p : DataProgram n m g w) : DataProgram n m g (w+1) :=
  Program.onWires (moreWork n (RecordWires m g) (Fin.castSuccEmb : Fin w ↪ Fin (w+1))) p

@[simp] theorem reserve_length (p : DataProgram n m g w) :
    (reserve p).length = p.length := Program.length_onWires _ _

theorem reserve_disjoint (p : DataProgram n m g w) :
    Sum.inr (Fin.last w) ∉ Program.support (reserve p) := by
  rw [reserve, Program.support_onWires]
  intro h
  obtain ⟨i,_,hi⟩ := Finset.mem_map.mp h
  rcases i with i|j
  · exact Sum.inl_ne_inr hi
  · exact Fin.castSucc_ne_last j (Sum.inr.inj hi)

theorem Accurate.advance {p : DataProgram n m g (w+1)} {q : DataProgram n m g w}
    (hp : Accurate P b e t p) (hq : Clean (legal n m g (Fin w)) Alternating q (step b P t h) δ) :
    Accurate P b (e+δ) (t+h) (p ++ (reserve q ++ [Returns.tick n m g w])) := by
  have hg := Clean.append hp (hq.more (Fin.castSuccEmb : Fin w ↪ Fin (w+1))) (target_unitary b P t)
    (fun _ => target_alternating b P t)
  rw [step_target] at hg
  rw [← List.append_assoc]
  exact Accurate.tick hg

/-- Each block advances the simulated endpoint once and presents it
at all requested intermediate cuts. `Y` retains the implementation
evidence attached to the active word of each block. -/
inductive Series (h a : ℝ) (r : ℕ) (Y : DataProgram n m g w → Prop) :
    ℕ → Run n m g (w+1) → Prop
  | nil : Series h a r Y 0 []
  | cons {k : ℕ} {l : Run n m g (w+1)} {q : DataProgram n m g w}
      (hq : Y q) (hl : Series h a r Y k l) :
      Series h a r Y (k+1)
        (⟨h-r*a,reserve q ++ [tick n m g w]⟩ :: (delays n m g w a r ++ l))

theorem build_series {Y : DataProgram n m g w → Prop}
    (hs : ∀ u : ℝ, 0 ≤ u → u+h ≤ T → ∃ p : DataProgram n m g w,
      Clean (legal n m g (Fin w)) Alternating p (step b P u h) δ ∧
      (p.length:ℝ) ≤ gateBound B n m P h ∧ Y p)
    (ht : 0 ≤ t) (hh : 0 < h) (ht' : t+k*h ≤ T) (ha : 0 ≤ a) (hd : 0 ≤ δ)
    (herr : e+k*δ + r*a*speed P n m g ≤ E) :
    ∃ l : Run n m g (w+1),
      Series h a r Y k l ∧ l.gaps = repeatBlock (cluster h a r) k ∧
      (∀ z ∈ l, 1 ≤ z.gates.length) ∧
      (l.word.length:ℝ) ≤ returnBound B n m k P (k*h) + k*((r:ℝ)+1) ∧
      ∀ p, Accurate P b e t p → l.Along (Accurate P b E) t p := by
  induction k generalizing t e with
  | zero =>
    refine ⟨[],.nil,rfl,by simp,by simp [returnBound],?_⟩
    intro p hp
    rw [Timeline.along_nil]
    apply hp.weaken
    simp only [Nat.cast_zero, zero_mul, add_zero] at herr
    exact (le_add_of_nonneg_right
      (mul_nonneg (by positivity) (speed_nonneg P n m g))).trans herr
  | succ k ih =>
    push_cast at ht' herr
    obtain ⟨q,hq,hc,hy⟩ := hs t ht (by nlinarith)
    obtain ⟨l,hser,hl,hpos,hcost,hal⟩ := ih (t:=t+h) (e:=e+δ) (by linarith)
      (by linarith) (by linarith)
    let z : Segment (Register n m g (w+1)) := ⟨h-r*a, reserve q ++ [Returns.tick n m g w]⟩
    refine ⟨z :: (delays n m g w a r ++ l),.cons hy hser,?_,?_,?_,?_⟩
    · rw [Timeline.gaps_cons,Timeline.gaps_append,delays_gaps,hl,repeatBlock]
      rfl
    · intro y hy
      rw [List.mem_cons,List.mem_append] at hy
      rcases hy with rfl|hy|hy
      · simp [z]
      · exact delays_nonempty _ _ _ _ _ _ _ hy
      · exact hpos y hy
    · simp only [Timeline.word_cons, Timeline.word_append, z, List.length_append, delays_length,
        reserve_length, List.length_singleton]
      unfold returnBound at hcost ⊢
      push_cast
      unfold gateBound at hc
      linarith
    · intro p hp
      rw [Timeline.along_cons]
      constructor
      · apply hp.weaken
        have hx := mul_nonneg (show 0 ≤ (r:ℝ)*a by positivity) (speed_nonneg P n m g)
        nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) hd]
      · change Timeline.Along _ (t+(h-r*a)) (p ++ (reserve q ++ [Returns.tick n m g w])) _
        rw [← add_sub_assoc]
        exact delays_along (hp.advance hq) ha
          (by nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) hd]) hal

theorem Intervals.periods (hs : Intervals P n m g b T δ w B)
    (ht : 0 ≤ t) (hh : 0 < h) (ht' : t+k*h ≤ T) (ha : 0 ≤ a) (hd : 0 ≤ δ)
    (herr : e+k*δ + r*a*speed P n m g ≤ E) :
    ∃ l : Run n m g (w+1),
      l.gaps = repeatBlock (cluster h a r) k ∧
      (∀ z ∈ l, 1 ≤ z.gates.length) ∧
      (l.word.length:ℝ) ≤ returnBound B n m k P (k*h) + k*((r:ℝ)+1) ∧
      ∀ p, Accurate P b e t p → l.Along (Accurate P b E) t p := by
  have hr (u : ℝ) (hu : 0 ≤ u) (hT : u+h ≤ T) :
      ∃ p : DataProgram n m g w, Clean (legal n m g (Fin w)) Alternating p (step b P u h) δ ∧
        (p.length:ℝ) ≤ gateBound B n m P h ∧ True := by
    obtain ⟨q,hq,hc⟩ := hs u h hu hh hT
    exact ⟨q,hq,hc,trivial⟩
  obtain ⟨l,_,hl⟩ := build_series (Y:=fun _ => True) hr ht hh ht' ha hd herr
  exact ⟨l,hl⟩

/-- Extra gates separate all requested cuts, including the first one in
each cluster. The additional clean wire is accounted for. -/
theorem Intervals.clustered (hs : Intervals P n m g b T δ w B)
    (hh : 0 < h) (ht : k*h ≤ T) (ha : 0 ≤ a) (hd : 0 ≤ δ)
    (herr : k*δ + r*a*speed P n m g ≤ E) :
    ∃ l : Run n m g (w+1),
      l.gaps = repeatBlock (cluster h a r) k ∧
      (∀ z ∈ l, 1 ≤ z.gates.length) ∧
      CleanReturns (recordCode m g) b P E l ∧
      (l.word.length:ℝ) ≤ returnBound B n m k P (k*h) + k*((r:ℝ)+1) := by
  obtain ⟨l,hl,hpos,hc,hal⟩ := hs.periods (t:=0) (e:=0) (k:=k) (r:=r) (E:=E)
    le_rfl hh (by simpa) ha hd (by simpa)
  refine ⟨l,hl,hpos,hal [] ?_,hc⟩
  rw [Accurate,target_zero]
  exact Clean.nil _ _

end CoulombDynamics.Returns
