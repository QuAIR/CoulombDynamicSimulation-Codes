module

public import Mathlib.Data.Nat.Log
public import Mathlib.Algebra.Order.Floor.Div
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-!
# Static windows for unequal leaf lengths

At any scale a window of three cells contains every eligible interval starting
in its first cell. Cell indices of equal residue modulo three can be visited in
parallel. The right boundary is padded, and no datum selects the schedule.
-/

@[expose] public section

namespace CoulombDynamics.Partition

/-- A contiguous leaf in the table. -/
structure LeafSpan where
  start : ℕ
  size : ℕ
  deriving DecidableEq, Repr

/-- A singleton or one of the three-cell windows at a dyadic scale. -/
inductive Tile where
  | point (i : ℕ)
  | cells (level index : ℕ)
  deriving DecidableEq, Repr

/-- Static pass count, equation `eq:sweeps`. -/
def sweepCount (W : ℕ) := 1 + 3 * Nat.clog 2 W

namespace Tile

def valid (S W : ℕ) : Tile → Prop
  | point i => i < S
  | cells j i => j < Nat.clog 2 W ∧ i < S ⌈/⌉ (2 ^ j)

def pass : Tile → ℕ
  | point _ => 0
  | cells j i => 1 + 3 * j + i % 3

def start : Tile → ℕ
  | point i => i
  | cells j i => i * (2 ^ j)

def width : Tile → ℕ
  | point _ => 1
  | cells j _ => 3 * (2 ^ j)

def disjoint (x y : Tile) : Prop :=
  x.start + x.width ≤ y.start ∨ y.start + y.width ≤ x.start

theorem pass_lt {S W : ℕ} {t : Tile} (ht : t.valid S W) : t.pass < sweepCount W := by
  cases t with
  | point => simp [pass, sweepCount]
  | cells j i =>
    rw [valid] at ht
    rw [pass, sweepCount]
    omega

theorem separate {x y : Tile} (h : x ≠ y) (hp : x.pass = y.pass) : x.disjoint y := by
  cases x with
  | point i =>
    cases y with
    | point k =>
      simp only [ne_eq, point.injEq] at h
      simp only [disjoint, start, width]
      omega
    | cells j k => rw [pass, pass] at hp; omega
  | cells j i =>
    cases y with
    | point k => rw [pass, pass] at hp; omega
    | cells l k =>
      rw [pass, pass] at hp
      have hj : j = l := by omega
      subst l
      have hik : i ≠ k := fun e => h (by rw [e])
      have hsep : i + 3 ≤ k ∨ k + 3 ≤ i := by omega
      simp only [disjoint, start, width, ← Nat.add_mul]
      exact hsep.imp (fun hi => Nat.mul_le_mul_right _ hi) (fun hk => Nat.mul_le_mul_right _ hk)

theorem padded {S W : ℕ} {t : Tile} (ht : t.valid S W) :
    t.start + t.width ≤ S + 3 * W := by
  cases t with
  | point i =>
    rw [valid] at ht
    rw [start, width]
    omega
  | cells j i =>
    rw [valid] at ht
    have hj := Nat.pow_lt_of_lt_clog ht.1
    have hc : 0 < 2 ^ j := by positivity
    have hi : i * 2 ^ j < S := by
      have h := not_le.mp (mt (ceilDiv_le_iff_le_mul hc).mpr (not_le.mpr ht.2))
      rwa [mul_comm]
    rw [start, width]
    omega

end Tile

namespace LeafSpan

def valid (S W : ℕ) (x : LeafSpan) : Prop :=
  0 < x.size ∧ x.size ≤ W ∧ x.start + x.size ≤ S

def disjoint (x y : LeafSpan) : Prop :=
  x.start + x.size ≤ y.start ∨ y.start + y.size ≤ x.start

def scale (x : LeafSpan) := Nat.log 2 (x.size - 1)

def cellSize (x : LeafSpan) := 2 ^ x.scale

def assigned (x : LeafSpan) : Tile :=
  if x.size = 1 then .point x.start else .cells x.scale (x.start / x.cellSize)

theorem scale_bounds (x : LeafSpan) (hx : 1 < x.size) :
    x.cellSize < x.size ∧ x.size ≤ 2 * x.cellSize := by
  have h1 := Nat.pow_log_le_self 2 (show x.size - 1 ≠ 0 by omega)
  have h2 := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (x.size - 1)
  rw [pow_succ, mul_comm] at h2
  unfold cellSize scale
  omega

theorem assigned_valid {S W : ℕ} {x : LeafSpan} (hx : x.valid S W) :
    x.assigned.valid S W := by
  obtain ⟨hp, hw, hs⟩ := hx
  rw [assigned]
  split
  · rw [Tile.valid]; omega
  · have hc := (x.scale_bounds (by omega)).1
    have hc0 : 0 < x.cellSize := by unfold cellSize; positivity
    refine ⟨(Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr (hc.trans_le hw), ?_⟩
    apply lt_of_not_ge
    intro h
    have hi := (ceilDiv_le_iff_le_mul hc0).mp h
    have hle := Nat.mul_div_le x.start x.cellSize
    omega

/-- The left endpoint determines the window, and the whole interval fits. -/
theorem contained {S W : ℕ} {x : LeafSpan} (hx : x.valid S W) :
    x.assigned.start ≤ x.start ∧
    x.start + x.size ≤ x.assigned.start + x.assigned.width := by
  have hp := hx.1
  rw [assigned]
  split
  · simp_all [Tile.start, Tile.width]
  · have hc := x.scale_bounds (by omega)
    have hc0 : 0 < x.cellSize := by unfold cellSize; positivity
    have hq := Nat.div_add_mod x.start x.cellSize
    have hr := Nat.mod_lt x.start hc0
    rw [Tile.start, Tile.width, mul_comm (x.start / x.cellSize)]
    change x.cellSize * (x.start / x.cellSize) ≤ x.start ∧
      x.start + x.size ≤ x.cellSize * (x.start / x.cellSize) + 3 * x.cellSize
    omega

theorem distinct_of_disjoint {S W : ℕ} {x y : LeafSpan} (hx : x.valid S W)
    (hy : y.valid S W) (h : x.disjoint y) : x.assigned ≠ y.assigned := by
  have hx0 := hx.1
  have hy0 := hy.1
  unfold disjoint at h
  unfold assigned
  split <;> split
  · simp; omega
  · simp
  · simp
  · intro he
    obtain ⟨hj, hi⟩ := Tile.cells.inj he
    have hc : x.cellSize = y.cellSize := by rw [cellSize, cellSize, hj]
    have hx' := (x.scale_bounds (by omega)).1
    have hy' := (y.scale_bounds (by omega)).1
    have hc0 : 0 < x.cellSize := by unfold cellSize; positivity
    rw [← hc] at hi hy'
    have hqx := Nat.div_add_mod x.start x.cellSize
    have hqy := Nat.div_add_mod y.start x.cellSize
    rw [← hi] at hqy
    have hrx := Nat.mod_lt x.start hc0
    have hry := Nat.mod_lt y.start hc0
    omega

theorem parallel_disjoint {S W : ℕ} {x y : LeafSpan} (hx : x.valid S W)
    (hy : y.valid S W) (h : x.disjoint y) (hp : x.assigned.pass = y.assigned.pass) :
    x.assigned.disjoint y.assigned :=
  Tile.separate (distinct_of_disjoint hx hy h) hp

end LeafSpan

/-- Full window cost of a quadratic scan, including disabled and padded cells. -/
def scanCharge (S W : ℕ) : ℕ :=
  S + ∑ j ∈ Finset.range (Nat.clog 2 W), (S ⌈/⌉ (2 ^ j)) * (3 * (2 ^ j)) ^ 2

theorem cells_width {S c : ℕ} (hc : 0 < c) (hS : c ≤ S) :
    (S ⌈/⌉ c) * c ≤ 2 * S := by
  rw [Nat.ceilDiv_eq_add_pred_div]
  have h := Nat.div_mul_le_self (S + c - 1) c
  omega

theorem scale_sum (n : ℕ) : (∑ j ∈ Finset.range n, 2 ^ j : ℕ) + 1 = 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

theorem scanCharge_le {S W : ℕ} (hw : 0 < W) (hs : W ≤ S) :
    scanCharge S W ≤ 37 * S * W := by
  have hgeo : (∑ j ∈ Finset.range (Nat.clog 2 W), 2 ^ j : ℕ) ≤ 2 * W := by
    rcases eq_or_lt_of_le (show 1 ≤ W by omega) with h | h
    · subst W; simp
    have ht := Nat.pow_pred_clog_lt_self 2 h
    rw [Nat.pred_eq_sub_one] at ht
    have he : Nat.clog 2 W = Nat.clog 2 W - 1 + 1 := by
      have hp := Nat.clog_pos (by decide : 1 < 2) h
      omega
    have hp : 2 ^ Nat.clog 2 W ≤ 2 * W := by
      nth_rw 1 [he]
      rw [pow_succ]
      omega
    have := scale_sum (Nat.clog 2 W)
    omega
  unfold scanCharge
  calc
    _ ≤ S + ∑ j ∈ Finset.range (Nat.clog 2 W), 18 * S * 2 ^ j := by
      refine Nat.add_le_add_left (Finset.sum_le_sum fun j hj => ?_) _
      have hc := Nat.pow_lt_of_lt_clog (Finset.mem_range.mp hj)
      have h := cells_width (by positivity : 0 < 2 ^ j) (hc.le.trans hs)
      calc
        _ = ((S ⌈/⌉ (2 ^ j)) * 2 ^ j) * (9 * 2 ^ j) := by ring
        _ ≤ (2 * S) * (9 * 2 ^ j) := Nat.mul_le_mul_right _ h
        _ = _ := by ring
    _ ≤ S * W + 18 * S * (2 * W) := by
      rw [← Finset.mul_sum]
      exact Nat.add_le_add (Nat.le_mul_of_pos_right S hw) (Nat.mul_le_mul_left _ hgeo)
    _ = _ := by ring

end CoulombDynamics.Partition
