module

public import CoulombDynamics.Partition.CacheRate

/-!
# A compiled instruction generator for the extent table

The machine makes a single tick per cell. The initial bank contains
only numerical parameters and a sequential counter. It is sufficient to
keep one generator and the two adjacent rows of the extent table.
-/

@[expose] public section

namespace CoulombDynamics.Partition.WidthCache.Generator

open Execution CoulombDynamics.Uniform
set_option maxHeartbeats 800000

variable {Q S D d w H : ℕ}

def inputBits (H w : ℕ) := max (registerBits H) w

theorem capacity_le (hd : D ≤ H) : capacity D ≤ 2^(registerBits H) := by
  have h : D+1 ≤ 2^H := Nat.succ_le_succ hd |>.trans Nat.lt_two_pow_self
  calc
    _ ≤ 2^H * (2^H * 4) := Nat.mul_le_mul h (Nat.mul_le_mul_right _ h)
    _ = 2^(H+(H+2)) := by rw [pow_add,pow_add]; rfl
    _ ≤ 2^(registerBits H) := Nat.pow_le_pow_right (by decide)
      (show H+(H+2) ≤ 4*(H+1) by omega)

theorem inputs_fit (hQ : Q ≤ H) (hs : S ≤ 2^H) (hd : D ≤ H) (w : ℕ)
    (j : Index D) : ∀ r, input Q S D w j.val r ≤ 2^inputBits H w := by
  have hr : registerBits H ≤ inputBits H w := le_max_left ..
  have hw : w ≤ inputBits H w := le_max_right ..
  have hh : H ≤ registerBits H := show H ≤ 4*(H+1) by omega
  have ha := (hh.trans hr).trans Nat.lt_two_pow_self.le
  have hb := Nat.pow_le_pow_right (by decide : 0 < 2) (hh.trans hr)
  have hc := (capacity_le hd).trans (Nat.pow_le_pow_right (by decide) hr)
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_
    (fun i => Fin.elim0 i)))))
  · exact hQ.trans ha
  · exact hs.trans hb
  · exact hd.trans ha
  · exact hw.trans Nat.lt_two_pow_self.le
  exact j.isLt.le.trans hc

def readCell (H Q S D w : ℕ) (j : Index D) : Request D :=
  let F := program H
  decode D (Machine.tick F (Machine.width F (inputBits H w)) (input Q S D w j.val))

theorem readCell_eq (hQ : Q ≤ H) (hs : S ≤ 2^H) (hd : D ≤ H) (w : ℕ)
    (j : Index D) : readCell H Q S D w j = request Q S w ((number D).symm j) := by
  simp only [readCell,Machine.tick_eq _ (inputs_fit hQ hs hd w j),request_eq _ _ _ _ hd]

def compileRow (H Q S D w : ℕ) : Layer D := Vector.ofFn (readCell H Q S D w)

def compile (H Q S D : ℕ) : ℕ → ℕ → List (Layer D)
  | 0, _ => []
  | d+1, w => compile H Q S D d (w-1) ++ [compileRow H Q S D w]

theorem compile_eq (hQ : Q ≤ H) (hs : S ≤ 2^H) (hd : D ≤ H) (d w : ℕ) :
    compile H Q S D d w = script Q S D d w := by
  induction d generalizing w with
  | zero => rfl
  | succ d ih =>
    rw [compile,script,ih,compileRow,layer]
    rw [show readCell H Q S D w = fun j => request Q S w ((number D).symm j) from
      funext (readCell_eq hQ hs hd w)]

def lookup (fee : Fee) (B H Q S d w : ℕ) : ℕ :=
  let l := compile H Q S d d w
  read (l.foldl (clock fee B) (Vector.replicate (capacity d) 0)) (location Q S d 0 0 S)

theorem lookup_eq (fee : Fee) (B : ℕ) (hQ : Q ≤ H) (hs : S ≤ 2^H) (hd : d ≤ H) (w : ℕ) :
    lookup fee B H Q S d w = answer fee B Q S d w := by
  rw [lookup,compile_eq hQ hs hd]
  rfl

def rowCharge (H D w : ℕ) : ℕ :=
  capacity D * (Machine.instructions (program H) 1 +
    Machine.storage (program H) (inputBits H w))

def cost (H D : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | d+1, w => cost H D d (w-1) + rowCharge H D w

def cellCount : Overhead := (Overhead.input+1)*((Overhead.input+1)*4)
def queryRate : Overhead := Overhead.input * (cellCount * charge)

theorem rowCharge_le (hd : D ≤ H) (hw : w ≤ H) :
    rowCharge H D w ≤ cellCount H * charge H := by
  have hb : w ≤ registerBits H := hw.trans (show H ≤ 4*(H+1) by omega)
  rw [rowCharge,inputBits,max_eq_left hb]
  refine Nat.mul_le_mul ?_ (charge_le H)
  change capacity D ≤ capacity H
  unfold capacity
  gcongr

theorem cost_le (hd : D ≤ H) (d : ℕ) (hw : w ≤ H) :
    cost H D d w ≤ d * (cellCount H * charge H) := by
  induction d generalizing w with
  | zero => simp [cost]
  | succ d ih =>
    rw [cost,Nat.succ_mul]
    exact Nat.add_le_add (ih (by omega)) (rowCharge_le hd hw)

theorem queryRate_le (hd : d ≤ H) (hw : w ≤ H) :
    cost H d d w ≤ queryRate H :=
  (cost_le hd d hw).trans (Nat.mul_le_mul_right _ hd)

end CoulombDynamics.Partition.WidthCache.Generator
