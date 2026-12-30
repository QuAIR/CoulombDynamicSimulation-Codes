module

public import CoulombDynamics.Uniform.Stream.PacedGates
public import CoulombDynamics.Uniform.Stream.ClockSync

/-!
# One finite instruction per event of the return clock

A packet owns all of its visits, including any empty visits after its
internal delimiter. The delimiter emits a zero-angle pulse too. The
physical cut is at completion of the packet. This convention aligns
the elapsed time even when a later synthesis perturbs padding gates.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Uniform.Clock.Board

open Execution Model Returns Returns.Streaming Stream.Cursor
open Rotation Rotation.Interpreter
open scoped Matrix.Norms.L2Operator
open CoulombDynamics.Frame (unitError unitError_pos)

variable {n m g C L a : ℕ} {r : Overhead} {β : Type}
    (B : Board n m g C L a r) (hn : 1 ≤ n) (b : ℕ)

/-- Public output of one accepted clock visit. -/
def issueOne (e : Report n m g L r) : Entry (W n m g L r) b :=
  match e.out.join with
  | none => silent (Paced.first hn B.hm) b
  | some t => Bank.render (charge r L) b (encodeTag t)

/-- One consumer call for each event. No look-ahead through empty nodes. -/
def pacedIssue (receive : β → Entry (W n m g L r) b → β) (u : β)
    (p : List (Packet C L a)) :=
  B.feed (fun v e => receive v (B.issueOne hn b e)) u p

def pacedTape (p : List (Packet C L a)) : List (Entry (W n m g L r) b) :=
  (B.log 0 p).map (B.issueOne hn b)

theorem pacedIssue_eq (receive : β → Entry (W n m g L r) b → β) (u : β)
    (p : List (Packet C L a)) :
    B.pacedIssue hn b receive u p = (B.pacedTape hn b p).foldl receive u := by
  rw [pacedIssue,B.feed_eq,pacedTape,List.foldl_map]

@[simp] theorem pacedTape_length (p : List (Packet C L a)) :
    (B.pacedTape hn b p).length = (B.log 0 p).length :=
  List.length_map _

def pacedWord (p : List (Packet C L a)) : Program (W n m g L r) :=
  Rotation.run (B.pacedTape hn b p)

@[simp] theorem pacedWord_length (p : List (Packet C L a)) :
    (B.pacedWord hn b p).length = (B.log 0 p).length := by
  rw [pacedWord,Rotation.run,Code.length_compile,List.length_map,pacedTape_length]

/-- The cursor is advanced from one row to the next. The real gaps are
used to state the deadline attached to each row and to no other end. -/
def pacedRows : ℕ → List (Packet C L a) → List ℝ → Run n m g (r L)
  | z,q::p,t::gaps =>
    let row := events B.reference.cap B.reference.rate (B.row z q)
    ⟨t,Rotation.run (row.map (B.issueOne hn b))⟩ :: pacedRows (B.clock z q .prev) p gaps
  | _,_,_ => []

def pacedRun (p : List (Packet C L a)) (gaps : List ℝ) := B.pacedRows hn b 0 p gaps

variable {p : List (Packet C L a)} {gaps : List ℝ}

theorem pacedRows_gaps (hp : p.length = gaps.length) (z : ℕ) :
    (B.pacedRows hn b z p gaps).gaps = gaps := by
  induction p generalizing z gaps with
  | nil =>
    have hg : gaps = [] := List.length_eq_zero_iff.mp hp.symm
    rw [hg]
    rfl
  | cons q p ih =>
    cases gaps with
    | nil => simp at hp
    | cons t gaps =>
      rw [pacedRows,Timeline.gaps_cons,ih (Nat.succ.inj hp)]

theorem pacedRows_word (hp : p.length = gaps.length) (z i : ℕ) :
    Timeline.word ((B.pacedRows hn b z p gaps).take i) =
      Rotation.run ((B.log z (p.take i)).map (B.issueOne hn b)) := by
  induction p generalizing z i gaps with
  | nil => cases gaps <;> cases i <;> rfl
  | cons q p ih =>
    cases gaps with
    | nil => simp at hp
    | cons t gaps =>
      cases i with
      | zero => rfl
      | succ i =>
        rw [pacedRows,List.take_succ_cons,Timeline.word_cons,ih (Nat.succ.inj hp),
          List.take_succ_cons,log,List.map_append]
        simp only [Rotation.run,List.map_append,Code.compile_append]

theorem paced_gaps (hp : p.length = gaps.length) : (B.pacedRun hn b p gaps).gaps = gaps :=
  B.pacedRows_gaps hn b hp 0

theorem paced_take (hp : p.length = gaps.length) (i : ℕ) :
    Timeline.word ((B.pacedRun hn b p gaps).take i) = B.pacedWord hn b (p.take i) :=
  B.pacedRows_word hn b hp 0 i

theorem paced_word (hp : p.length = gaps.length) :
    (B.pacedRun hn b p gaps).word = B.pacedWord hn b p := by
  have hl : (B.pacedRun hn b p gaps).length = p.length :=
    (Timeline.length_gaps _).symm.trans ((congrArg List.length (B.paced_gaps hn b hp)).trans hp.symm)
  have h := B.paced_take hn b hp p.length
  rwa [List.take_of_length_le hl.le,List.take_length] at h

theorem paced_length (hp : p.length = gaps.length) :
    (B.pacedRun hn b p gaps).word.length = (B.log 0 p).length := by
  rw [B.paced_word hn b hp,pacedWord_length]

/-- Dropping the empty visits and the delimiter recovers the original
instruction list, including all repeated occurrences. -/
def payload (e : Report n m g L r) := e.out.join.map encodeTag

theorem payloads (p : List (Packet C L a)) :
    ((B.log 0 p).map payload).filterMap id = (B.symbols p).filterMap id := by
  rw [symbols]
  generalize B.log 0 p = t
  induction t with
  | nil => rfl
  | cons e t ih =>
    rw [List.map_cons,List.filterMap_cons,List.filterMap_cons]
    cases h : e.out with
    | none =>
      simp only [id,payload,h,Option.join_none,Option.map_none]
      exact ih
    | some a =>
      cases a <;> simp [payload,h] at ih ⊢ <;> exact ih

theorem paced_fill (p : List (Packet C L a)) :
    B.pacedWord hn b p =
      Paced.fill (finiteGate b) (read (silent (Paced.first (g:=g) (W:=Fin (r L)) hn B.hm) b)).gate
        ((B.log 0 p).map payload) := by
  simp only [pacedWord,Rotation.run,Code.compile,pacedTape,Paced.fill,List.map_map]
  apply List.map_congr_left
  intro e _
  simp only [Function.comp_apply,issueOne,payload]
  cases e.out.join with
  | none => rfl
  | some t =>
    simp only [Bank.generate_eq (pack_admitted t) b]
    rfl

theorem paced_lift (p : List (Packet C L a)) :
    ∃ u, Program.eval u = Program.eval (((B.symbols p).filterMap id).map interpret) ∧
      Execution.Pointwise (unitError b) u (B.pacedWord hn b p) := by
  rw [paced_fill]
  apply Paced.lift _ (silent_eval _ _) _ (unitError_pos _).le
  rw [B.payloads]
  apply finite_pointwise (w:=charge r L)
  intro s hs
  obtain ⟨x,hx,h⟩ := List.mem_filterMap.mp hs
  exact B.admitted p x hx s h


variable {P : Parameters} {σ σ₀ ε δ G : ℝ} {l k j : Run n m g (r L)}

/-- Logical instruction prefix of the same packets, before adding the
zero-angle words and evaluating the finite rotations. -/
theorem logical_take (h : B.Agreement P σ gaps p l k) (i : ℕ) :
    (((B.symbols (p.take i)).filterMap id).map interpret) = Timeline.word (l.take i) := by
  have h₀ {α : Type} (s u : List α) : s.foldl (fun v y => v ++ [y]) u = u ++ s := by
    induction s generalizing u with
    | nil => simp
    | cons y s ih => rw [List.foldl_cons,ih,List.append_assoc,List.singleton_append]
  have eq := (h.2.2 i (fun v y => v ++ [y]) []).1
  rw [B.logical_eq,h₀,h₀,List.nil_append,List.nil_append] at eq
  rw [← erase_marks,← eq]
  generalize B.symbols (p.take i) = t
  induction t with
  | nil => rfl
  | cons a t ih =>
    cases a with
    | none => exact ih
    | some a => exact congrArg (List.cons (interpret a)) ih

theorem paced_take_lift (hp : p.length = gaps.length)
    (h : B.Agreement P σ gaps p l k) (i : ℕ) :
    ∃ u, Program.eval u = Program.eval (Timeline.word (l.take i)) ∧
      Execution.Pointwise (unitError b) u (Timeline.word ((B.pacedRun hn b p gaps).take i)) := by
  rw [B.paced_take hn b hp i,← B.logical_take h i]
  exact B.paced_lift hn b _

/-- The synthesis pass may make a different perturbation at every
occurrence, including the zero-angle instructions. -/
theorem paced_edits (hp : p.length = gaps.length)
    (h : B.Agreement P σ gaps p l k)
    (hc : CleanReturns (recordCode m g) B.mode P σ₀ l)
    (hd : 0 ≤ δ)
    (hbudget : σ₀ + (B.log 0 p).length * (unitError b + δ) ≤ ε)
    (hG : ((B.log 0 p).length:ℝ) ≤ G)
    (hk : Edits δ (B.pacedRun hn b p gaps) j) : RunSpec P B.mode ε gaps G j := by
  have hg := B.paced_gaps hn b hp
  have hg' : l.gaps = gaps := h.1.2.2.2.1.1
  have hl := B.paced_length hn b hp
  have hlen : (j.word.length:ℝ) ≤ G := by rw [hk.word.length,hl]; exact hG
  have hu : CleanReturns (recordCode m g) B.mode P ε j := by
    intro u v hu
    obtain ⟨s,t,hs,he⟩ := Edits.split (hu ▸ hk : Edits δ (B.pacedRun hn b p gaps) (u++v))
    have ht : (B.pacedRun hn b p gaps).take s.length = s := by rw [hs,List.take_left]
    have htime : Timeline.elapsed (l.take s.length) = u.elapsed := by
      have hg₁ : Timeline.gaps (l.take s.length) = u.gaps := by
        rw [he.gaps,← congrArg Timeline.gaps ht]
        simp only [Timeline.gaps,List.map_take]
        rw [show l.map Returns.Segment.gap = (B.pacedRun hn b p gaps).map Returns.Segment.gap
          from hg'.trans hg.symm]
      exact congrArg List.sum hg₁
    have hh := hc (l.take s.length) (l.drop s.length) (List.take_append_drop _ _).symm
    rw [htime,List.nil_append] at hh
    obtain ⟨a,ha,ha'⟩ := B.paced_take_lift hn b hp h s.length
    rw [ht] at ha'
    have hi := (ha'.trans he.word).clean (Paced.transport hh ha)
    rw [← ha'.length] at hi
    have hcount : (s.word.length:ℝ) ≤ (B.log 0 p).length := by
      rw [← hl,hs,Timeline.word_append,List.length_append]
      exact_mod_cast Nat.le_add_right _ _
    rw [List.nil_append]
    exact hi.weaken ((add_le_add_right
      (mul_le_mul_of_nonneg_right hcount (add_nonneg (unitError_pos _).le hd)) σ₀).trans hbudget)
  exact ⟨hk.gaps.trans hg,hlen,hu,hu.reduced,hu.certified⟩

theorem unchanged {W : Type} [Fintype W] [DecidableEq W] (hd : 0 ≤ δ)
    (t : Timeline W) : Edits δ t t := by
  have hr (p : Program W) : Execution.Pointwise δ p p := by
    induction p with
    | nil => exact .nil
    | cons g p ih => exact .cons rfl (by rw [sub_self,norm_zero]; exact hd) ih
  induction t with
  | nil => exact .nil
  | cons z t ih => exact .cons z.gap (hr _) ih

theorem paced_of_clean (hp : p.length = gaps.length)
    (h : B.Agreement P σ gaps p l k)
    (hc : CleanReturns (recordCode m g) B.mode P σ₀ l)
    (hd : 0 ≤ δ)
    (hbudget : σ₀ + (B.log 0 p).length * (unitError b + δ) ≤ ε)
    (hG : ((B.log 0 p).length:ℝ) ≤ G) :
    RunSpec P B.mode ε gaps G (B.pacedRun hn b p gaps) ∧
      ∀ j, Edits δ (B.pacedRun hn b p gaps) j → RunSpec P B.mode ε gaps G j :=
  ⟨B.paced_edits hn b hp h hc hd hbudget hG (unchanged hd _),
    fun _ => B.paced_edits hn b hp h hc hd hbudget hG⟩

theorem paced_spec (hp : p.length = gaps.length)
    (h : B.Agreement P σ gaps p l k) (hd : 0 ≤ δ)
    (hbudget : σ + (B.log 0 p).length * (unitError b + δ) ≤ ε)
    (hG : ((B.log 0 p).length:ℝ) ≤ G) :
    RunSpec P B.mode ε gaps G (B.pacedRun hn b p gaps) ∧
      ∀ j, Edits δ (B.pacedRun hn b p gaps) j → RunSpec P B.mode ε gaps G j :=
  B.paced_of_clean hn b hp h h.1.2.2.2.1.2.2.1 hd hbudget hG

end CoulombDynamics.Uniform.Clock.Board
