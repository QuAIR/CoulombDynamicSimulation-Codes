module

public import CoulombDynamics.Uniform.Reading.Reader

/-!
# Every query to the common model is supplied by a bounded integer program
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Uniform.Reading.Reader

open Model CoulombDynamics.Frame

open Machine

variable {x : Reading} {n m C L b k : ℕ}

def limit (C L b k : ℕ) := C + L + 2*b + k + 5

structure Answers (x : Reading) (C L b k : ℕ) : Prop where
  box : read (limit C L b k) b k x.box .side =
    ((witness (x.model b) (x.time b)).box k).code
  time : read (limit C L b k) b k x.clock .time =
    ((witness (x.model b) (x.time b)).time k).code
  horizon : read (limit C L b k) b k x.clock .horizon =
    ((witness (x.model b) (x.horizon b)).time k).code
  charge : ∀ i, read (limit C L b k) b k (x.weight i) .amount =
    ((witness (x.model b) (x.time b)).weight i k).code
  position : ∀ i j, read (limit C L b k) b k (x.coordinate i j) .coord =
    ((witness (x.model b) (x.time b)).coordinate i j k).code
  accuracy : read (limit C L b k) (L+4) k 0 .accuracy =
    (DyadicSample.ofFloor k (tolerance L)).code
  steps : instructions program 1 ≤ factor program
  space : storage program (limit C L b k) ≤ factor program * (limit C L b k + 1)

/-- The box, charge and coordinate answers are independent of the choice
of time. Only the clock request changes between deployments. -/
theorem answers (h : Reading.Bounded n C L b x) (k : ℕ) : Answers x C L b k := by
  let w := limit C L b k
  have hk : k ≤ w := by unfold w limit; omega
  have hb : b ≤ w := by unfold w limit; omega
  obtain ⟨_,hx,ht,hq,hy⟩ := h
  have upper {a : ℕ} {z : ℤ} (hu : z.natAbs ≤ 2^a) (hw : a ≤ w) : z.natAbs ≤ 2^w :=
    hu.trans (Nat.pow_le_pow_right (by decide) hw)
  have hc := upper ht (by unfold w limit; omega)
  refine ⟨?_,?_,?_,?_,?_,?_,(costs w).1,(costs w).2⟩
  · rw [executed (upper hx (by unfold w limit; omega)) hb hk,side_value]
    change convert b k _ = floorCode k (min (x.model b).side (2^k))
    rw [convert_eq,box_grid]
  · rw [executed hc hb hk]
    change convert b k (x.clock.toNat-1) = floorCode k (x.time b)
    rw [convert_eq,time_grid]
  · rw [executed hc hb hk]
    change convert b k (x.clock.toNat-1+2^b) = floorCode k (x.horizon b)
    rw [convert_eq,horizon_grid]
  · intro i
    rw [executed (upper (hq i) (by unfold w limit; omega)) hb hk]
    change convert b k ((x.weight i).toNat+1) = floorCode k ((x.model b).charge i)
    rw [convert_eq,charge_grid]
  · intro i j
    rw [executed (upper (hy i j) (by unfold w limit; omega)) hb hk]
    change convert b k (residue (x.coordinate i j) (2^b)) =
      floorCode k (Int.fract (gridValue b (x.coordinate i j)))
    rw [convert_eq,fractional]
  · rw [executed (z:=0) (by simp) (show L+4 ≤ w by unfold w limit; omega) hk]
    change convert (L+4) k 1 = floorCode k (tolerance L)
    rw [convert_eq,tolerance_grid]

theorem all_queries (h : Possible x n m C L) :
    ∀ k, Answers x C L (digits C L) k := by
  obtain ⟨p,T,ε,h⟩ := h
  obtain ⟨s,rfl⟩ := h.observed
  have hp := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h.lower
  have ht := h.legal.scale.2.2.1.trans hp
  exact answers (bounded s _ h.legal.admissible (h.legal.scale.1.trans hp) h.legal.time
    (by linarith))

end CoulombDynamics.Uniform.Reading.Reader
