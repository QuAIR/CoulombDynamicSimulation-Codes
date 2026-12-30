module

public import CoulombDynamics.Uniform.Stream.Paced
public import CoulombDynamics.Uniform.Rotation.Tape
public import CoulombDynamics.Execution.Registers

/-!
# Issuing a finite zero-angle instruction at an empty visit

All padding acts on a pre-existing data wire. Estimates charge every
occurrence, including the extra instructions. The logical comparison
program in the lifting lemma is used only in the proof.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Uniform

open Execution Model Matrix
open scoped Matrix.Norms.L2Operator

namespace Rotation

variable {W : Type}

/-- The all-zero finite word for a unary pulse. -/
def silent (i : W) (b : ℕ) : Entry W b :=
  (.unary i,⟨⟨0,Nat.succ_pos _⟩,⟨0,by positivity⟩⟩)

@[simp] theorem silent_eval [Fintype W] [DecidableEq W] (i : W) (b : ℕ) :
    (read (silent i b)).gate.eval = 1 := by
  change place (oneWire i) (((silent i b).2.pulse.matrix).submatrix
    (Equiv.funUnique (Fin 1) Bit) (Equiv.funUnique (Fin 1) Bit)) = 1
  have h : (silent i b).2.pulse.matrix = 1 := by
    simp [Pulse.matrix,Digits.pulse,silent,angle,gridValue]
  rw [h,submatrix_one_equiv,place_one]

end Rotation

namespace Paced

open Stream.Cursor Rotation

variable {W α : Type} {n m g b v r d : ℕ}

/-- The first bit of the first momentum axis of electron zero. -/
def first (hn : 1 ≤ n) (hm : 1 ≤ m) : Wires n (RecordWires m g) W :=
  .inl (⟨0,hn⟩,.inl (0,⟨0,by
    by_contra! h
    have hc : Nat.clog 2 (2*m+1) = 0 := by omega
    have h' := Nat.le_pow_clog (b:=2) (by decide) (2*m+1)
    rw [hc,pow_zero] at h'
    omega⟩))

def fill (f : α → Gate W) (pad : Gate W) (t : List (Option α)) : Program W :=
  t.map (fun a => (a.map f).getD pad)

variable [Fintype W] [DecidableEq W] {η δ ε : ℝ} {p q : Program W}

theorem fill_eval (f : α → Gate W) {pad : Gate W} (hp : pad.eval = 1)
    (t : List (Option α)) :
    Program.eval (fill f pad t) = Program.eval ((t.filterMap id).map f) := by
  induction t with
  | nil => rfl
  | cons a t ih =>
    cases a with
    | none =>
      change Program.eval (pad :: fill f pad t) = Program.eval ((t.filterMap id).map f)
      rw [Program.eval_cons,hp,mul_one,ih]
    | some a =>
      change Program.eval (f a :: fill f pad t) = Program.eval (f a :: (t.filterMap id).map f)
      rw [Program.eval_cons,Program.eval_cons,ih]

/-- Lift any occurrence-dependent perturbation through the insertion
of identity gates. The padding itself can be perturbed in a second pass. -/
theorem lift (f : α → Gate W) {pad : Gate W} (hp : pad.eval = 1)
    (t : List (Option α)) (hη : 0 ≤ η)
    (h : Execution.Pointwise η p ((t.filterMap id).map f)) :
    ∃ q, Program.eval q = Program.eval p ∧ Execution.Pointwise η q (fill f pad t) := by
  induction t generalizing p with
  | nil => exact ⟨p,rfl,h⟩
  | cons a t ih =>
    cases a with
    | none =>
      obtain ⟨q,he,hq⟩ := ih h
      exact ⟨pad :: q,by rw [Program.eval_cons,hp,mul_one,he],
        .cons (b:=pad) rfl (by rw [sub_self,norm_zero]; exact hη) hq⟩
    | some a =>
      change Execution.Pointwise η p (f a :: (t.filterMap id).map f) at h
      cases h with
      | @cons p _ g _ hs he h =>
        obtain ⟨q,eq,hq⟩ := ih h
        exact ⟨g :: q,by rw [Program.eval_cons,Program.eval_cons,eq],.cons hs he hq⟩

variable {ι : Type*} [Fintype ι] {e : ι ↪ Bits W} {S : (ι → ℂ) → Prop}
    {A : Matrix ι ι ℂ}

theorem transport (h : Clean e S p A ε) (he : Program.eval q = Program.eval p) :
    Clean e S q A ε := by
  intro ψ hψ
  simp only [Execution.residual,he]
  exact h ψ hψ

variable {t : List (Entry W b)} (x : Walk n r d t) (hv : n ≤ v) (i : W)

omit [Fintype W] [DecidableEq W] in
theorem tape_as_fill :
    Rotation.run (tape x hv (silent i b)) =
      fill (fun a => (read a).gate) (read (silent i b)).gate
        ((logEntries x hv).map Dispatch.out) := by
  simp only [Rotation.run,Code.compile,tape,fill,List.map_map]
  apply List.map_congr_left
  intro a _
  simp only [Function.comp_apply,item]
  cases a.out <;> rfl

omit [Fintype W] [DecidableEq W] in
theorem unpadded :
    (((logEntries x hv).map Dispatch.out).filterMap id).map (fun a => (read a).gate) =
      Rotation.run t := by
  rw [List.filterMap_map,Function.id_comp,erase]
  exact (List.map_map (f:=read) (g:=Instruction.gate) (l:=t)).symm

theorem eval :
    Program.eval (Rotation.run (tape x hv (silent i b))) = Program.eval (Rotation.run t) := by
  rw [tape_as_fill,fill_eval _ (silent_eval _ _),unpadded]

theorem clean (h : Clean e S (Rotation.run t) A ε) :
    Clean e S (Rotation.run (tape x hv (silent i b))) A ε :=
  transport h (eval x hv i)

theorem pointwise (hη : 0 ≤ η) (h : Execution.Pointwise η p (Rotation.run t)) :
    ∃ q, Program.eval q = Program.eval p ∧
      Execution.Pointwise η q (Rotation.run (tape x hv (silent i b))) := by
  rw [tape_as_fill]
  exact lift _ (silent_eval _ _) _ hη (by rwa [unpadded])

omit [Fintype W] [DecidableEq W] in
@[simp] theorem gates :
    (Rotation.run (tape x hv (silent i b))).length = x.activeSteps := by
  rw [Rotation.run,Code.length_compile,List.length_map,length]

theorem twice (hη : 0 ≤ η) (hc : Clean e S p A ε)
    (h : Execution.Pointwise η p (Rotation.run t))
    (hk : Execution.Pointwise δ (Rotation.run (tape x hv (silent i b))) q) :
    Clean e S q A (ε + x.activeSteps * (η+δ)) := by
  obtain ⟨u,he,hu⟩ := pointwise x hv i hη h
  have hh := (hu.trans hk).clean (transport hc he)
  rwa [← hu.length,gates] at hh


section Marks

variable {α : Type} (t u : List (Dispatch (Option α))) (f : α → Gate W)

def word (pad : Gate W) : Program W := (t.map (mark f pad)).filterMap id

omit [Fintype W] [DecidableEq W] in
theorem word_length (pad : Gate W) : (word t f pad).length ≤ t.length := by
  exact (List.length_filterMap_le _ _).trans_eq (List.length_map (f:=mark f pad))

omit [Fintype W] [DecidableEq W] in
theorem word_append (pad : Gate W) :
    word (t++u) f pad = word t f pad ++ word u f pad :=
  strip_append t u f pad

theorem word_eval {pad : Gate W} (hp : pad.eval = 1) :
    Program.eval (word t f pad) =
      Program.eval (((t.filterMap Dispatch.out).filterMap id).map f) := by
  rw [word,strip,← slots]
  exact fill_eval _ hp _

theorem word_pointwise {pad : Gate W} (hp : pad.eval = 1) (hη : 0 ≤ η)
    (h : Execution.Pointwise η p (((t.filterMap Dispatch.out).filterMap id).map f)) :
    ∃ q, Program.eval q = Program.eval p ∧ Execution.Pointwise η q (word t f pad) := by
  rw [word,strip]
  rw [← slots] at h
  exact lift _ hp _ hη h

/-- The prefix of a perturbed complete program is perturbed in its own
right, using exactly the same cut as the finite tape. -/
theorem cut (pad : Gate W)
    (h : Execution.Pointwise δ (word (t++u) f pad) q) :
    Execution.Pointwise δ (word t f pad) (q.take (word t f pad).length) := by
  rw [word_append] at h
  obtain ⟨a,c,eq,ha,_⟩ := h.split
  rwa [eq,← ha.length,List.take_left]

/-- Both render and synthesis errors are charged against the longer prefix. -/
theorem prefix_clean {pad : Gate W} (hp : pad.eval = 1) (hη : 0 ≤ η)
    (hc : Clean e S p A ε)
    (h : Execution.Pointwise η p (((t.filterMap Dispatch.out).filterMap id).map f))
    (hk : Execution.Pointwise δ (word (t++u) f pad) q) :
    Clean e S (q.take (word t f pad).length) A (ε + (word t f pad).length * (η+δ)) := by
  obtain ⟨x,he,hx⟩ := word_pointwise t f hp hη h
  have hi := (hx.trans (cut t u f pad hk)).clean (transport hc he)
  rwa [← hx.length] at hi

end Marks

end Paced
end CoulombDynamics.Uniform
