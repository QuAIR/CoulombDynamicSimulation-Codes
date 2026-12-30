module

public import CoulombDynamics.Returns.Blocks
public import CoulombDynamics.Model.Bounds
public import CoulombDynamics.Workspace.Diagonal

/-!
# Separating clustered cuts by a physical phase flip

The extra wire is disjoint from the simulation. Its ideal value remains
zero, and the inserted gates contribute exactly one event per request.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Returns

open Execution Fermion Model

open scoped Matrix.Norms.L2Operator

variable {n m g w r : ℕ} {P : Parameters} {b : Picture} {e E t a : ℝ}

def tick (n m g w : ℕ) : Gate (Register n m g (w+1)) :=
  unary (.inr (Fin.last w)) (phasePulse Real.pi)

theorem tick_clean (n m g w : ℕ) :
    Clean (legal n m g (Fin (w+1))) (fun _ => True) [tick n m g w] 1 0 := by
  let q : Code (Register n m g (w+1)) := [.one (.inr (Fin.last w)) (phasePulse Real.pi)]
  have h (x : Config n m g) :
      Workspace.Phases q (legal n m g (Fin (w+1)) x) 0 := by
    have hu := Workspace.single_angle (.inr (Fin.last w)) Real.pi
      (legal n m g (Fin (w+1)) x)
    simpa [legal] using! hu
  have ha := Workspace.phase_clean _ q _ h
  simpa only [Workspace.cis_zero, Matrix.diagonal_one] using! ha

def Accurate (P : Parameters) (b : Picture) (e : ℝ) (t : ℝ)
    (p : DataProgram n m g w) : Prop :=
  Clean (legal n m g (Fin w)) Alternating p (target b P t) e

theorem Accurate.weaken {p : DataProgram n m g w}
    (h : Accurate P b e t p) (he : e ≤ E) : Accurate P b E t p := Clean.weaken h he

theorem Accurate.tick {p : DataProgram n m g (w+1)} (h : Accurate P b e t p) :
    Accurate P b e t (p ++ [Returns.tick n m g w]) := by
  have hx := Clean.append h (tick_clean n m g w) (target_unitary b P t) (fun _ _ => trivial)
  rw [one_mul, add_zero] at hx
  exact hx

def speed (P : Parameters) (n m g : ℕ) : ℝ :=
  ‖(H P : Op n m g)‖ + ‖(A P : Op n m g)‖

theorem speed_nonneg (P : Parameters) (n m g : ℕ) : 0 ≤ speed P n m g :=
  add_nonneg (norm_nonneg _) (norm_nonneg _)

theorem Accurate.earlier {p : DataProgram n m g w} (h : Accurate P b e t p)
    {u : ℝ} (hu : 0 ≤ u) (he : e+u*speed P n m g ≤ E) :
    Accurate P b E (t-u) p := by
  have hn := norm_target_sub (n:=n) (m:=m) (g:=g) b P t (t-u)
  rw [sub_sub_cancel, abs_of_nonneg hu] at hn
  exact (Clean.replace h hn).weaken he

def delays (n m g w : ℕ) (a : ℝ) (r : ℕ) : Run n m g (w+1) :=
  List.replicate r ⟨a,[tick n m g w]⟩

@[simp] theorem delays_gaps (n m g w : ℕ) (a : ℝ) (r : ℕ) :
    (delays n m g w a r).gaps = List.replicate r a := by
  simp [Timeline.gaps, delays]

@[simp] theorem delays_length (n m g w : ℕ) (a : ℝ) (r : ℕ) :
    (delays n m g w a r).word.length = r := by
  simp [Timeline.length_word, delays]

theorem delays_nonempty (n m g w : ℕ) (a : ℝ) (r : ℕ) :
    ∀ z ∈ delays n m g w a r, 1 ≤ z.gates.length := by
  intro z hz
  obtain ⟨_,rfl⟩ := List.mem_replicate.mp hz
  exact le_rfl

/-- The comparison to a time *inside* this cluster is local. The rightmost
cut and the induction hypothesis still carry the smaller endpoint error. -/
theorem delays_along {p : DataProgram n m g (w+1)} {l : Run n m g (w+1)}
    (hp : Accurate P b e t p) (ha : 0 ≤ a) (he : e+r*a*speed P n m g ≤ E)
    (hl : ∀ q, Accurate P b e t q → l.Along (Accurate P b E) t q) :
    (delays n m g w a r ++ l).Along (Accurate P b E) (t-r*a) p := by
  induction r generalizing p with
  | zero => simpa [delays] using hl p hp
  | succ r ih =>
    rw [delays,List.replicate_succ,List.cons_append,Timeline.along_cons]
    refine ⟨hp.earlier (by positivity) he,?_⟩
    rw [show t - (↑(r+1:ℕ):ℝ)*a + a = t - r*a by push_cast; ring]
    apply ih hp.tick
    push_cast at he
    nlinarith [mul_nonneg ha (speed_nonneg P n m g)]

end CoulombDynamics.Returns
