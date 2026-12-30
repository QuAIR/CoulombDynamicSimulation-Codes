module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Workspace.InPlace
public import CoulombDynamics.Workspace.Multiplex

/-!
# Reversible completion of a checked partial bijection

Only the forward map, a proposed inverse and one computable admission bit
are needed. Failure leaves the input unchanged and sets an orthogonal
flag. The construction is unitary on the whole register, including inputs
on which these three networks are inconsistent.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Partial

open Execution Borrow Network

variable {I : Type} [Fintype I] [Address I] [DecidableEq I]

def accepted (f g : Network I I) (u : Network I Unit) (x : Bits I) : Prop :=
  u.run x () = 1 ∧ g.run (f.run x) = x

instance instAccepted (f g : Network I I) (u : Network I Unit) (x : Bits I) :
    Decidable (accepted f g u x) := by unfold accepted; infer_instance

def check (f g : Network I I) (u : Network I Unit) :=
  u.times (same (f.thenNet g) (route id))

def forward (f g : Network I I) (u : Network I Unit) : Network (I ⊕ Unit) (I ⊕ Unit) :=
  let b := check f g u
  (route Sum.inl).thenNet ((mux b f (route id)).fork b.negate)

def backward (g : Network I I) : Network (I ⊕ Unit) (I ⊕ Unit) :=
  let keep := route (Sum.inl : I → I ⊕ Unit)
  (mux (bit (.inr ())) keep (keep.thenNet g)).fork (fixed _ 0)

def flag (x : Bits I) (b : Bit) : Bits (I ⊕ Unit) := Sum.elim x (fun _ => b)

theorem check_run (f g : Network I I) (u : Network I Unit) (x : Bits I) :
    (check f g u).run x () = if accepted f g u x then 1 else 0 := by
  rw [check, run_times, run_same, run_thenNet, run_route, Function.comp_id]
  unfold accepted
  by_cases h : g.run (f.run x) = x
  · simp only [h, and_true, ite_true, mul_one]
    generalize u.run x () = b
    fin_cases b <;> rfl
  · simp [h]

theorem forward_run (f g : Network I I) (u : Network I Unit) (x : Bits I) :
    (forward f g u).run (flag x 0) =
      if accepted f g u x then flag (f.run x) 0 else flag x 1 := by
  rw [forward, run_thenNet, run_route, show flag x 0 ∘ Sum.inl = x from rfl,
    run_fork, run_mux, check_run, run_route, Function.comp_id]
  funext j
  rcases j with i|⟨⟩
  · split <;> simp [flag, *]
  · simp only [Sum.elim_inr, run_negate, check_run]
    split <;> rfl

theorem backward_run (g : Network I I) (x : Bits I) (b : Bit) :
    (backward g).run (flag x b) = flag (if b = 1 then x else g.run x) 0 := by
  rw [backward, run_fork, run_mux, run_bit, run_thenNet, run_route]
  rfl

theorem roundtrip (f g : Network I I) (u : Network I Unit) (x : Bits I) :
    (backward g).run ((forward f g u).run (flag x 0)) = flag x 0 := by
  rw [forward_run]
  split
  · rename_i h
    rw [backward_run, ite_eq_right zero_ne_one, h.2]
  · rw [backward_run, ite_eq_left rfl]

abbrev Work (f g : Network I I) (u : Network I Unit) := Scratch (forward f g u) (backward g)

set_option synthInstance.maxSize 512 in
instance instWorkDecidableEq (f g : Network I I) (u : Network I Unit) :
    DecidableEq (Work f g u) := inferInstance

def circuit (f g : Network I I) (u : Network I Unit) :
    Code ((I ⊕ Unit) ⊕ Work f g u) :=
  inPlace (forward f g u) (backward g)

theorem circuit_moves (f g : Network I I) (u : Network I Unit) (x : Bits I) :
    Moves (circuit f g u) (Sum.elim (flag x 0) 0)
      (Sum.elim (if accepted f g u x then flag (f.run x) 0 else flag x 1) 0) := by
  rw [← forward_run]
  exact inPlace_moves _ _ _ (roundtrip f g u x)

theorem circuit_sends (f g : Network I I) (u : Network I Unit) (x : Bits I) :
    Sends (Code.compile (circuit f g u)) (Sum.elim (flag x 0) 0)
      (Sum.elim (if u.run x () = 1 ∧ g.run (f.run x) = x then flag (f.run x) 0
        else flag x 1) 0) := circuit_moves _ _ _ _

theorem check_size (f g : Network I I) (u : Network I Unit) :
    (check f g u).size ≤ f.size + g.size + u.size + 26*(Fintype.card I)^2 +
        156*Fintype.card I + 28 := by
  rw [check, size_times]
  have := size_same (f.thenNet g) (route id)
  simp only [size_thenNet, size_route] at this
  omega

theorem forward_size (f g : Network I I) (u : Network I Unit) :
    (forward f g u).size ≤ 3*f.size + 2*g.size + 2*u.size +
        53*(Fintype.card I)^2 + 343*Fintype.card I + 62 := by
  simp only [forward, size_thenNet, size_route, size_fork, size_negate]
  have h := size_mux (check f g u) f (route id)
  rw [size_route] at h
  have := check_size f g u
  omega

theorem backward_size (g : Network I I) :
    (backward g).size ≤ g.size + (Fintype.card I)^2 + 31*Fintype.card I + 3 := by
  simp only [backward, size_fork, size_fixed]
  let p := route (Sum.inl : I → I ⊕ Unit)
  have h := size_mux (bit (.inr ())) p (p.thenNet g)
  simp only [p, size_bit, size_thenNet, size_route] at h
  omega

def bound (f g : Network I I) (u : Network I Unit) : ℕ :=
  3*f.size + 3*g.size + 2*u.size + 54*(Fintype.card I)^2 + 377*Fintype.card I + 68

theorem circuit_length (f g : Network I I) (u : Network I Unit) :
    (circuit f g u).length ≤ 2*bound f g u := by
  rw [circuit, length_inPlace, Fintype.card_sum, Fintype.card_unit, bound]
  have := (forward f g u).cost_le.trans (forward_size f g u)
  have := (backward g).cost_le.trans (backward_size g)
  omega

theorem card_work (f g : Network I I) (u : Network I Unit) :
    Fintype.card (Work f g u) ≤ bound f g u := by
  unfold Work
  rw [card_scratch, Fintype.card_sum, Fintype.card_unit, bound]
  have := (forward f g u).memory_le.trans (forward_size f g u)
  have := (backward g).memory_le.trans (backward_size g)
  omega

end CoulombDynamics.Workspace.Partial
