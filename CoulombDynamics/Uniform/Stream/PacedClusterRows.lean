module

public import CoulombDynamics.Uniform.Stream.PacedClock
public import CoulombDynamics.Uniform.Stream.ClusterTags

/-!
# Filling every visit of the repeated-packet clock

The electronic carrier of the zero-angle instruction is already in
the register. The marker wire for the later short delays is separate.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Uniform.Clock.Board

open Execution Model Returns Returns.Streaming Stream.Cursor
open Rotation Rotation.Interpreter
open Matrix

variable {n m g C L d : ℕ} {r : Overhead} {P : Parameters} {δ t : ℝ}
    (B : Board n m g C L d r) (hn : 1 ≤ n)

def resting : Label n m g L r :=
  ⟨.one (Paced.first hn B.hm) (phasePulse 0),
    Pulse.Label.phase (Fraction.fits_literal 0 (by simp)) (by simp)⟩

theorem resting_eval : (B.resting hn).gate.eval = 1 := by
  change place (oneWire (Paced.first (W:=Fin (r L)) (g:=g) hn B.hm))
    ((phasePulse 0).matrix.submatrix (Equiv.funUnique (Fin 1) Bit)
      (Equiv.funUnique (Fin 1) Bit)) = 1
  have h : (phasePulse 0).matrix = 1 := by simp [Pulse.matrix,phasePulse]
  rw [h,submatrix_one_equiv,place_one]

def periodTag (e : Report n m g L r) : Label n m g L r :=
  e.out.join.getD (B.resting hn)

/-- One finite list per packet, used only to state the emitted program. -/
def periodsAt : ℕ → List (Packet C L d) → List (List (Label n m g L r))
  | _,[] => []
  | z,q::p =>
    let es := events B.reference.cap B.reference.rate (B.row z q)
    es.map (B.periodTag hn) :: periodsAt (B.clock z q .prev) p

def periodRun (h : ℝ) (z : ℕ) (p : List (Packet C L d)) : Run n m g (r L) :=
  (B.periodsAt hn z p).map (fun v => ⟨h,v.map Tagged.gate⟩)

theorem period_gaps (h : ℝ) (z : ℕ) (p : List (Packet C L d)) :
    (B.periodRun hn h z p).gaps = List.replicate p.length h := by
  induction p generalizing z with
  | nil => rfl
  | cons q p ih =>
    change h :: (B.periodRun hn h (B.clock z q .prev) p).gaps = _
    rw [ih,List.length_cons,List.replicate_succ]

theorem period_length (h : ℝ) (z : ℕ) (p : List (Packet C L d)) :
    (B.periodRun hn h z p).word.length = (B.log z p).length := by
  induction p generalizing z with
  | nil => rfl
  | cons q p ih =>
    let es := events B.reference.cap B.reference.rate (B.row z q)
    change (((es.map (B.periodTag hn)).map Tagged.gate) ++
      (B.periodRun hn h (B.clock z q .prev) p).word).length = _
    rw [List.length_append,List.length_map,List.length_map,ih,log,List.length_append]

def bodyGates (es : List (Report n m g L r)) : Program (W n m g L r) :=
  ((es.filterMap Dispatch.out).filterMap id).map Tagged.gate

theorem body_append (x y : List (Report n m g L r)) :
    bodyGates (x++y) = bodyGates x ++ bodyGates y := by
  simp only [bodyGates,List.filterMap_append,List.map_append]

theorem period_eval (es : List (Report n m g L r)) :
    Program.eval ((es.map (B.periodTag hn)).map Tagged.gate) = Program.eval (bodyGates es) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [List.map_cons,List.map_cons,Program.eval_cons,ih]
    rw [show e :: es = [e] ++ es from rfl,body_append,Program.eval_append]
    congr 1
    cases h : e.out with
    | none => simp [periodTag,bodyGates,h,B.resting_eval hn]
    | some u => cases u <;> simp [periodTag,bodyGates,h,B.resting_eval hn]

theorem body_decoded {p : List (Packet C L d)} {l : Run n m g (r L)}
    (he : (B.symbols p).map (Option.map interpret) = marked l) :
    bodyGates (B.log 0 p) = l.word := by
  rw [← erase_marks,← he,symbols,bodyGates]
  generalize (B.log 0 p).filterMap Dispatch.out = v
  induction v with
  | nil => rfl
  | cons a v ih =>
    cases a with
    | none => exact ih
    | some x =>
      change x.gate :: _ = interpret (encodeTag x) :: _
      rw [interpret_pack,ih]

variable (h : ℝ)

set_option maxHeartbeats 500000 in
theorem period_steps {p : List (Packet C L d)} {l : Run n m g (r L)} (z : ℕ)
    (hg : l.gaps = List.replicate p.length h)
    (hu : ∀ i, bodyGates (B.log z (p.take i)) = Timeline.word (l.take i))
    (hs : Steps (recordCode m g) B.mode P δ t l) :
    Steps (recordCode m g) B.mode P δ t (B.periodRun hn h z p) := by
  induction p generalizing z t l with
  | nil => exact trivial
  | cons q p ih =>
    cases l with
    | nil => simp [List.replicate_succ] at hg
    | cons a l =>
      rw [Timeline.gaps_cons,List.length_cons,List.replicate_succ,List.cons.injEq] at hg
      rw [Steps] at hs
      let es := events B.reference.cap B.reference.rate (B.row z q)
      have hfirst : bodyGates es = a.gates := by
        have ha := hu 1
        simpa only [List.take_succ_cons,List.take_zero,log,List.append_nil,Timeline.word_cons,
          Timeline.word_nil] using ha
      have htail (i : ℕ) :
          bodyGates (B.log (B.clock z q .prev) (p.take i)) = Timeline.word (l.take i) := by
        have ha := hu (i+1)
        rw [List.take_succ_cons,List.take_succ_cons,log,body_append,Timeline.word_cons] at ha
        change bodyGates es ++ _ = a.gates ++ _ at ha
        rw [hfirst] at ha
        exact List.append_cancel_left ha
      change Steps (recordCode m g) B.mode P δ t (⟨h,(es.map (B.periodTag hn)).map Tagged.gate⟩ ::
        B.periodRun hn h (B.clock z q .prev) p)
      rw [Steps]
      have hh := hs.1
      have hh' := hs.2
      rw [hg.1] at hh hh'
      exact ⟨Paced.transport hh ((B.period_eval hn es).trans (congrArg Program.eval hfirst)),
        ih _ hg.2 htail hh'⟩

end CoulombDynamics.Uniform.Clock.Board
