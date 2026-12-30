module

public import CoulombDynamics.Returns.Prefix

/-!
# From interval routines to a single circuit for an arbitrary output schedule
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Returns

open Execution Fermion Model

variable {n m g w a : ℕ} {T ε δ : ℝ} {P : Parameters} {b : Picture}

abbrev Register (n m g w : ℕ) := Wires n (RecordWires m g) (Fin w)
abbrev Run (n m g w : ℕ) := Timeline (Register n m g w)

/-- A routine with one fixed workspace, for all subintervals of the horizon. -/
def Intervals (P : Parameters) (n m g : ℕ) (b : Picture) (T δ : ℝ) (w a : ℕ) : Prop :=
  ∀ t h : ℝ, 0 ≤ t → 0 < h → t+h ≤ T →
    ∃ p : Program (Register n m g w),
      Clean (legal n m g (Fin w)) Alternating p (step b P t h) δ ∧
      (p.length:ℝ) ≤ gateBound a n m P h

theorem Intervals.build (h : Intervals P n m g b T δ w a)
    (gaps : List ℝ) (pos : ∀ x ∈ gaps, 0 < x) (t : ℝ) (ht : 0 ≤ t) (ht' : t+gaps.sum ≤ T) :
    ∃ l : Run n m g w, l.gaps = gaps ∧ Steps (recordCode m g) b P δ t l ∧
      ∀ z ∈ l, (z.gates.length:ℝ) ≤ gateBound a n m P z.gap := by
  induction gaps generalizing t with
  | nil => exact ⟨[],rfl,by trivial,by simp⟩
  | cons d ds ih =>
    have hd := pos d List.mem_cons_self
    have hs : ∀ x ∈ ds, 0 < x := fun x hx => pos _ (List.mem_cons_of_mem _ hx)
    have hd' : 0 ≤ ds.sum := List.sum_nonneg (by exact fun x hx => (hs x hx).le)
    rw [List.sum_cons, ← add_assoc] at ht'
    obtain ⟨p,hp,hc⟩ := h t d ht hd (by linarith)
    obtain ⟨l,hl,hst,hcost⟩ := ih hs (t+d) (by linarith) ht'
    refine ⟨⟨d,p⟩ :: l,by rw [Timeline.gaps_cons,hl],?_,?_⟩
    · rw [Steps]
      exact ⟨hp,hst⟩
    · intro z hz
      rcases List.mem_cons.mp hz with rfl|hz
      · exact hc
      · exact hcost _ hz

/-- Joint accuracy and the actual reduced-state task for the same timeline. -/
def Achieves (P : Parameters) (n m g : ℕ) (b : Picture) (ε : ℝ)
    (gaps : List ℝ) (w : ℕ) (G : ℝ) : Prop :=
  ∃ l : Run n m g w, l.gaps = gaps ∧
    CleanReturns (recordCode m g) b P ε l ∧ ReturnsAt (recordCode m g) b P ε l ∧
    (l.word.length:ℝ) ≤ G

theorem Intervals.achieves (h : Intervals P n m g b T δ w a)
    (gaps : List ℝ) (pos : ∀ x ∈ gaps, 0 < x) (ht : gaps.sum ≤ T)
    (hd : 0 ≤ δ) (he : gaps.length * δ ≤ ε) :
    Achieves P n m g b ε gaps w (returnBound a n m gaps.length P gaps.sum) := by
  obtain ⟨l,hl,hs,hc⟩ := h.build gaps pos 0 le_rfl (by simpa)
  have len : l.length = gaps.length := by rw [← hl, Timeline.length_gaps]
  have ht' : l.elapsed = gaps.sum := by rw [Timeline.elapsed,hl]
  have clean := hs.budget.clean (ε:=ε) hd (by rwa [len])
  refine ⟨l,hl,clean,clean.reduced,?_⟩
  simpa only [len,ht'] using Steps.cost hc

theorem Achieves.weaken {G G' : ℝ} {gaps : List ℝ}
    (h : Achieves P n m g b ε gaps w G) (h' : G ≤ G') :
    Achieves P n m g b ε gaps w G' := by
  obtain ⟨l,hl,hc,hr,hg⟩ := h
  exact ⟨l,hl,hc,hr,hg.trans h'⟩

theorem Achieves.native {G : ℝ} {gaps : List ℝ} (h : Achieves P n m g b ε gaps w G) :
    ∃ l : Run n m g w, l.gaps = gaps ∧ (l.word.length:ℝ) ≤ G ∧
      ∀ u v, l = u ++ v →
        Native.Certified (legal n m g (Fin w)) Alternating u.word (target b P u.elapsed) ε := by
  obtain ⟨l,hl,hc,_,hg⟩ := h
  exact ⟨l,hl,hg,hc.certified⟩

end CoulombDynamics.Returns
