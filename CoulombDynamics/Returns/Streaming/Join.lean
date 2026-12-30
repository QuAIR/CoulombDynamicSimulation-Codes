module

public import CoulombDynamics.Returns.Streaming.Traversal
public import CoulombDynamics.Returns.Replacement

/-!
# The time-ordered stream and its output boundaries
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Returns.Streaming

open Execution Fermion Model FinalTime.Builder

variable {n m g w a c : ℕ} {P : Parameters} {b : Picture} {T δ ε G : ℝ}

theorem Pieces.build (h : Pieces P n m g b T δ w a c)
    (gaps : List ℝ) (pos : ∀ x ∈ gaps, 0 < x) (t : ℝ) (ht : 0 ≤ t) (ht' : t+gaps.sum ≤ T) :
    ∃ l : Run n m g w, l.gaps = gaps ∧ Steps (recordCode m g) b P δ t l ∧
      ∀ z ∈ l, (z.gates.length:ℝ) ≤ gateBound a n m P z.gap ∧
        Program.Printable c z.gates ∧ Nonempty (Uniform.Walk (chargeOf a n m P z) c c z.gates) := by
  induction gaps generalizing t with
  | nil => exact ⟨[],rfl,by trivial,by simp⟩
  | cons d ds ih =>
    have hd := pos d List.mem_cons_self
    have hs : ∀ x ∈ ds, 0 < x := fun x hx => pos _ (List.mem_cons_of_mem _ hx)
    have hd' : 0 ≤ ds.sum := List.sum_nonneg (by exact fun x hx => (hs x hx).le)
    rw [List.sum_cons, ← add_assoc] at ht'
    obtain ⟨p,hp,hc,hx⟩ := h t d ht hd (by linarith)
    obtain ⟨l,hl,hst,hcost⟩ := ih hs (t+d) (by linarith) ht'
    refine ⟨⟨d,p⟩ :: l,by rw [Timeline.gaps_cons,hl],?_,?_⟩
    · rw [Steps]
      exact ⟨hp,hst⟩
    · intro z hz
      rcases List.mem_cons.mp hz with rfl|hz
      · exact ⟨hc,hx⟩
      · exact hcost _ hz

def Emit (n K : ℕ) (G : ℝ) (c : ℕ) {W : Type} (l : Timeline W) : Prop :=
  Nonempty (Uniform.Walk (volume (K*n) G) (2*c+1) (2*c+1) l.word) ∧
  Nonempty (Uniform.Walk (volume (K*n) G) (2*(c+3)+1) (2*(c+3)+1) (marked l))

theorem Pieces.join (h : Pieces P n m g b T δ w a c)
    (gaps : List ℝ) (pos : ∀ x ∈ gaps, 0 < x) (ht : gaps.sum ≤ T) (hn : 1 ≤ n)
    (hd : 0 ≤ δ) (he : gaps.length * δ ≤ ε) :
    let G := returnBound a n m gaps.length P gaps.sum
    ∃ l : Run n m g w, RunSpec P b ε gaps G l ∧ (∀ z ∈ l, Program.Printable c z.gates) ∧
      Emit n gaps.length G c l := by
  obtain ⟨l,hl,hs,hc⟩ := h.build gaps pos 0 le_rfl (by simpa)
  have len : l.length = gaps.length := by rw [← hl, Timeline.length_gaps]
  have ht' : l.elapsed = gaps.sum := by rw [Timeline.elapsed,hl]
  have clean := hs.budget.clean (ε:=ε) hd (by rwa [len])
  have hg := fun z hz => (hc z hz).1
  refine ⟨l,⟨hl,?_,clean,clean.reduced,clean.certified⟩,fun z hz => (hc z hz).2.1,?_⟩
  · simpa only [len,ht'] using Steps.cost hg
  rw [← len,← ht']
  have hv := charge_sum l hg
  have hl' : l.length ≤ volume (l.length*n) (returnBound a n m l.length P l.elapsed) :=
    (Nat.le_mul_of_pos_right _ hn).trans (Nat.le_add_right _ _)
  refine ⟨⟨sequence l Segment.gates (chargeOf a n m P) (fun z hz => (hc z hz).2.2) hl' hv⟩,?_⟩
  exact ⟨sequence l (fun z => z.gates.map some ++ [none]) (chargeOf a n m P)
    (fun z hz => ⟨addMarker (hc z hz).2.2.some⟩) hl' hv⟩

end CoulombDynamics.Returns.Streaming
