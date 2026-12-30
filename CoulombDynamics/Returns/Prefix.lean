module

public import CoulombDynamics.Returns.Timeline
public import CoulombDynamics.Execution.Certified
public import CoulombDynamics.Execution.Resources

/-!
# Error at every prefix of a fixed word

Successor segments see the actual, possibly imperfect and entangled
output of the preceding gates. The clean-input hypothesis on a local
simulation is used only at the ideal prefix.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Returns

open Execution Fermion Model Matrix

variable {n m g : ℕ} {D W : Type} [Fintype D] [DecidableEq D] [Fintype W] [DecidableEq W]
    {b : Picture} {P : Parameters} {ε δ t : ℝ} {e : Record m g ↪ Bits D}
    {l : Timeline (Wires n D W)}

def Steps (e : Record m g ↪ Bits D) (b : Picture) (P : Parameters) (δ : ℝ) :
    ℝ → Timeline (Wires n D W) → Prop
  | _, [] => True
  | t, z :: rest =>
    Clean (initial n W e) Alternating z.gates (step b P t z.gap) δ ∧
      Steps e b P δ (t+z.gap) rest

theorem Steps.prefix {u v : Timeline (Wires n D W)} (h : Steps e b P δ t (u++v)) :
    Steps e b P δ t u := by
  induction u generalizing t with
  | nil => trivial
  | cons z u ih =>
    rw [List.cons_append, Steps] at h
    rw [Steps]
    exact ⟨h.1,ih h.2⟩

theorem Steps.accumulate (hl : Steps e b P δ t l) {p : Program (Wires n D W)}
    (hp : Clean (initial n W e) Alternating p (target b P t) ε) :
    Clean (initial n W e) Alternating (p ++ l.word) (target b P (t+l.elapsed))
      (ε + l.length*δ) := by
  induction l generalizing p ε t with
  | nil => simpa
  | cons z l ih =>
    rw [Steps] at hl
    have hc := hp.append hl.1 (target_unitary b P t) (fun _ => target_alternating b P t)
    rw [step_target] at hc
    have h := ih hl.2 hc
    rw [Timeline.word_cons, Timeline.elapsed_cons, ← List.append_assoc, ← add_assoc,
      List.length_cons, Nat.cast_add, Nat.cast_one]
    rwa [show ε + ((l.length:ℝ)+1)*δ = ε+δ+l.length*δ by ring]

/-- Accumulated joint error, retaining the exact number of completed calls. -/
def PrefixBudget (e : Record m g ↪ Bits D) (b : Picture) (P : Parameters) (δ : ℝ)
    (l : Timeline (Wires n D W)) : Prop :=
  ∀ u v, l = u ++ v → Clean (initial n W e) Alternating u.word
    (target b P u.elapsed) (u.length * δ)

theorem Steps.budget (hl : Steps e b P δ 0 l) : PrefixBudget e b P δ l := by
  intro u v he
  subst l
  have hp : Clean (initial n W e) Alternating [] (target b P 0) 0 := by
    rw [target_zero]
    exact Clean.nil _ _
  simpa using hl.prefix.accumulate hp

theorem PrefixBudget.clean (h : PrefixBudget e b P δ l) (hd : 0 ≤ δ)
    (he : l.length*δ ≤ ε) : CleanReturns e b P ε l := by
  intro u v hu
  have hc : (u.length:ℝ)*δ ≤ ε := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hd) he
    rw [hu,List.length_append]
    exact_mod_cast Nat.le_add_right _ _
  simpa using (h u v hu).weaken hc

theorem CleanReturns.certified [Address D] [Address W] (h : CleanReturns e b P ε l)
    (u v : Timeline (Wires n D W)) (hu : l = u ++ v) :
    Native.Certified (initial n W e) Alternating u.word (target b P u.elapsed) ε := by
  simpa using (h u v hu).certified

omit [Fintype D] [DecidableEq D] [Fintype W] [DecidableEq W] in
theorem Steps.cost {a : ℕ} (hl : ∀ z ∈ l, (z.gates.length:ℝ) ≤ gateBound a n m P z.gap) :
    (l.word.length:ℝ) ≤ returnBound a n m l.length P l.elapsed := by
  induction l with
  | nil => simp [returnBound]
  | cons z l ih =>
    rw [Timeline.word_cons, List.length_append, Nat.cast_add, List.length_cons,
      Timeline.elapsed_cons, returnBound_add]
    exact add_le_add (hl z List.mem_cons_self)
      (ih fun y hy => hl y (List.mem_cons_of_mem _ hy))

end CoulombDynamics.Returns
