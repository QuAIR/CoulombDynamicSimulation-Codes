module

public import CoulombDynamics.Endpoints.Family

/-!
# The full fermion sector from disjoint pairs

For odd populations the last record need not be paired. A single
record is covered by the direct circuit.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.FinalTime

open Model Execution CoulombDynamics.Frame CoulombDynamics.Uniform

open Fermion Workspace.Borrow

variable {g C : ℕ} {r s : Overhead}

def WithMargin (g C : ℕ) (r : Overhead) : Prop :=
  ∀ n m, ∀ p : Parameters, ∀ T ε : ℝ, Instance p n m C T ε →
    let j := budgetLog n m T ε
    ImplementsWithin (n:=n) (m:=m) (g:=g) Alternating (lab p T) (3*ε/4) (r j)
      (gateBound (r j) n m p T)

theorem WithMargin.exact_bound (h : WithMargin g C r) : FermionBound g C r := by
  intro n m hn hm p ha T ε ht he he'
  obtain ⟨q,hq,hc⟩ := h n m p T ε ⟨ha,hn,hm,ht,he,he'⟩
  exact ⟨q,hq.weaken (by linarith),hc⟩

theorem ManyPairs.with_margin (hp : ManyPairs g C 3 r) (hd : AllInputs .scan g C s) :
    WithMargin g C (r+s) := by
  intro n m p T ε hi
  let j := budgetLog n m T ε
  have ht := hi.time
  have hn := hi.electrons
  by_cases h : n = 1
  · subst n
    have hx := hd.scan hi
    simp only [Nat.cast_one,one_mul] at hx
    have hs : s (budgetLog 1 m T ε) ≤ (r+s) (budgetLog 1 m T ε) := Nat.le_add_left _ _
    exact (hx.restrict (fun _ _ => trivial)).weaken hs (gateBound_mono hs ht)
  let e := donors n (n/2) (by omega)
  have hr : r j ≤ (r+s) j := Nat.le_add_right _ _
  exact ((hp n m p T ε hi (n/2) (by omega) e).restrict
    (fun _ hψ => paired_of_alternating e hψ)).weaken hr (gateBound_mono hr ht)

theorem ManyPairs.fermions (hp : ManyPairs g C 3 r) (hd : AllInputs .scan g C s) :
    FermionBound g C (r+s) := (hp.with_margin hd).exact_bound

theorem ManyPairs.monotone_size {c c' : ℕ} (hp : ManyPairs g C c r) (hc : c' ≤ c) :
    ManyPairs g C c' r :=
  fun n m p T ε hi k hk => hp n m p T ε hi k (hk.trans (Nat.mul_le_mul_right _ hc))

theorem ManyPairs.weaken {c : ℕ} (hp : ManyPairs g C c r)
    (hr : ∀ j, r j ≤ s j) : ManyPairs g C c s := by
  intro n m p T ε hi k hk e
  exact (hp n m p T ε hi k hk e).weaken (hr _) (gateBound_mono (hr _) hi.time)

end CoulombDynamics.FinalTime
