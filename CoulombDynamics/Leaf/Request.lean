module

public import CoulombDynamics.Leaf.Draw
public import CoulombDynamics.Leaf.TraceSelect

/-!
# Arithmetic decoding of a support request

The low base-W digits of a draw specify a sorted list of distinct
records. A complete-copy test also rejects the zero-width case.
The list is already in the order used by the catalog.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator

open CoulombDynamics.Model CoulombDynamics.Frame
open scoped Classical


open Slots

structure Request (w q : ℕ) where
  count : Choice q
  draw : Draw w q

namespace Request
variable {w q W : ℕ} (r : Request w q)

def degree := r.count.val % (q+1)
def size := r.degree + 1
def bound (W : ℕ) := W^r.size
def index (W i : ℕ) := r.draw.val / W^i % W

theorem degree_lt : r.degree < q+1 := Nat.mod_lt _ (Nat.succ_pos q)
theorem size_le : r.size ≤ q+1 := r.degree_lt
theorem size_pos : 0 < r.size := Nat.succ_pos _

def sorted (W : ℕ) :=
  ∀ i j, i < j → j < r.size → r.index W i < r.index W j

structure Valid (W : ℕ) : Prop where
  count : fresh (q+1) (binarySize (q+1)) r.count.val
  draw : fresh (r.bound W) (drawSize w q) r.draw.val
  sorted : r.sorted W

def rows (h : 0 < W) : Fin r.size → Fin W :=
  finFunctionFinEquiv.symm (digit (pow_pos h r.size) r.draw.val)

theorem row_val (h : 0 < W) (i : Fin r.size) :
    (r.rows h i).val = r.index W i.val := by
  change r.draw.val % W^r.size / W^i.val % W = _
  have hd : W^i.val * W ∣ W^r.size := by rw [← pow_succ]; exact Nat.pow_dvd_pow _ i.isLt
  rw [← Nat.mod_mul_right_div_self,Nat.mod_mod_of_dvd _ hd,Nat.mod_mul_right_div_self]
  rfl

theorem sorted_iff (h : 0 < W) : r.sorted W ↔ StrictMono (r.rows h) := by
  constructor
  · intro hs x y hxy
    rw [Fin.lt_def,row_val,row_val]
    exact hs _ _ hxy y.isLt
  · intro hs i j hij hj
    have hh := hs (show (⟨i,hij.trans hj⟩ : Fin r.size) < ⟨j,hj⟩ from hij)
    rw [Fin.lt_def,row_val,row_val] at hh
    exact hh

variable {r}

namespace Valid

theorem pos (h : r.Valid W) : 0 < W := by
  by_contra! he
  have h₀ := h.draw
  rw [Nat.eq_zero_of_le_zero he,fresh,bound,zero_pow r.size_pos.ne',mul_zero] at h₀
  exact Nat.not_lt_zero _ h₀

theorem strict (h : r.Valid W) : StrictMono (r.rows h.pos) :=
  (r.sorted_iff _).mp h.sorted

def picked (h : r.Valid W) := entries (r.rows h.pos)

theorem card (h : r.Valid W) : h.picked.card = r.size := entries_card h.strict

theorem small (h : r.Valid W) : h.picked.card ≤ q+1 := h.card.trans_le r.size_le

theorem row_mem (h : r.Valid W) (i : Fin r.size) : r.rows h.pos i ∈ h.picked :=
  Finset.mem_image_of_mem _ (Finset.mem_univ _)

theorem roster {V : Type*} (h : r.Valid W) (e : Fin W ↪ V) (i : Fin r.size) :
    (rosterOrder e h.picked ⟨i.val,by rw [Finset.card_map,h.card]; exact i.isLt⟩).val =
      e (r.rows h.pos i) := by
  have he := Finset.orderEmbOfFin_unique h.card h.row_mem h.strict
  exact congrArg e (congrFun he.symm i)

end Valid
end Request
end CoulombDynamics.Leaf
