module

public import CoulombDynamics.Uniform.Stream.Reattach
public import CoulombDynamics.Uniform.Stream.Erase
public import CoulombDynamics.Returns.Streaming.Finite

/-!
# Certifying the same finite source words at all return times

The word stream is supplied as data. Keeping it fixed through the
synchronization argument ensures that the final perturbation result
applies to exactly the integer instructions consumed by the renderer.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Uniform.Clock.Trace

open Execution Model Returns Returns.Streaming FinalTime.Builder
open Rotation Stream.Cursor
open CoulombDynamics.Frame (unitError unitError_pos)

variable {α β W : Type} {n m g w K a c L d v bits : ℕ} {work T δ G ε : ℝ}
    {l k : Timeline W} {P : Parameters} {mode : Picture} {gaps : List ℝ} {r s : Overhead}

theorem synchronize {t : List (Option (Source W))}
    (h : t.map (Option.map interpret) = marked l)
    (ha : ∀ x ∈ t, Allowed c x) (hf : t.map (Option.map (finiteGate a)) = marked k)
    (ht : Walk.Streamed (marked l) v d bits work) :
    Returns.Streaming.Synchronized a c l k v d bits work := by
  obtain ⟨y,hy⟩ := ht
  obtain ⟨u,hu,hu'⟩ := Stream.reattach y.code (h.trans y.emit.symm)
  let x : Walk v d d t := ⟨u,hu',.of_map y.bound hu⟩
  have hx := (Walk.account_iff (x:=x) (y:=y) (g:=Option.map interpret) hu).mpr hy
  let f := Option.map (finiteGate (W:=W) a)
  refine ⟨t,x,y,hu,ha,hf,hx,hy,(Walk.account_iff (x:=x) (y:=x.map f) (g:=f) rfl).mp hx,?_⟩
  intro z
  rw [← hu,dispatch_map,dispatch_map]
  rfl

theorem same_initial {p q x y : List α}
    (h : p++x = q++y) (hl : p.length = q.length) : p = q := by
  have he := congrArg (List.take p.length) h
  rw [List.take_left,hl,List.take_left] at he
  exact he

theorem cut_length [Fintype W] [DecidableEq W] (he : Edits δ l k) (i : ℕ) :
    (marked (k.take i)).length = (marked (l.take i)).length := by
  induction he generalizing i with
  | nil => rfl
  | cons t hp _ ih =>
    cases i with
    | zero => rfl
    | succ i =>
      rw [List.take_succ_cons,List.take_succ_cons,marked_cons,marked_cons,
        List.length_append,List.length_append,List.length_map,List.length_map,
        List.length_cons,List.length_cons,ih,hp.length]

theorem cut [Fintype W] [DecidableEq W]
    {p t : List (Option (Source W))} (i : ℕ)
    (hp : ∃ x, t = p++x)
    (hl : p.map (Option.map interpret) = marked (l.take i))
    (hk : t.map (Option.map (finiteGate a)) = marked k)
    (he : Edits δ l k) :
    p.map (Option.map (finiteGate a)) = marked (k.take i) := by
  obtain ⟨x,rfl⟩ := hp
  rw [List.map_append] at hk
  apply same_initial (hk.trans ((congrArg marked (List.take_append_drop i k).symm).trans
    (marked_append _ _)))
  rw [cut_length he,← hl,List.length_map,List.length_map]

variable {l₀ k₀ : Run n m g w}

def Matches (P : Parameters) (mode : Picture) (ε : ℝ) (gaps : List ℝ) (r s : Overhead)
    (L : ℕ) (t : List (Option (Source (Register n m g w)))) (l k : Run n m g w) : Prop :=
  let a := FinalTime.operationBits r L+1
  let G := returnBound (r L) n m gaps.length P gaps.sum
  t.map (Option.map interpret) = marked l ∧
  t.map (Option.map (finiteGate a)) = marked k ∧
  (∀ x ∈ t, Allowed (s L) x) ∧
  RunSpec P mode ε gaps G l ∧ Traffic P gaps.length gaps.sum r s L l ∧
  Rendering P gaps.length gaps.sum r s L a (s L) l k ∧
  Encoded a (s L) k ∧ Edits (unitError a) l k ∧ RunSpec P mode ε gaps G k ∧
    ∀ u, Edits (unitError a) k u → RunSpec P mode ε gaps G u

theorem Matches.finite {t : List (Option (Source (Register n m g w)))}
    (h : Matches P mode ε gaps r s L t l₀ k₀) :
    FiniteProgram P n m g mode ε gaps w r s L :=
  ⟨l₀,h.2.2.2.1,h.2.2.2.2.1,k₀,h.2.2.2.2.2⟩

theorem certify {t : List (Option (Source (Register n m g w)))}
    (h : Reserved P mode ε (FinalTime.operationError r L) (s L) l₀)
    (hr : RunSpec P mode ε gaps (returnBound (r L) n m gaps.length P gaps.sum) l₀)
    (ht : Traffic P gaps.length gaps.sum r s L l₀)
    (he : t.map (Option.map interpret) = marked l₀) (ha : ∀ x ∈ t, Allowed (s L) x) :
    ∃ k, Matches P mode ε gaps r s L t l₀ k := by
  let a := FinalTime.operationBits r L
  obtain ⟨k,hk,hen,hed⟩ := render_marked (a+1) he ha
  have h₂ : unitError (a+1) + unitError (a+1) ≤ unitError a := by
    rw [unitError,unitError,pow_succ]
    field_simp
    linarith
  have h₁ := (le_add_of_nonneg_right (unitError_pos _).le).trans h₂
  exact ⟨k,he,hk,ha,hr,ht,synchronize he ha hk ht.2,hen,hed,h.correct hr (hed.mono h₁),
    fun _ hu => h.correct hr ((hed.trans hu).mono h₂)⟩

end CoulombDynamics.Uniform.Clock.Trace
