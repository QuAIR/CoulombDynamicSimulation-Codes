module

public import CoulombDynamics.Partition.ExtentStack

/-!
# Accounting for an entire table lookup

Both the instruction count and the storage sum charge every entry of
every layer, even for a lookup that visits just one final cell. The
storage sum in particular bounds a machine that reuses its two banks.
-/

@[expose] public section

namespace CoulombDynamics.Partition.WidthCache

open CoulombDynamics.Uniform.Machine

variable {Q S d warm D A B : ℕ} {fee : Fee}

def rowSize (D B : ℕ) := capacity D * (B+10)

def weight (D B : ℕ) := (2*capacity D+rowSize D B+1)*(rowSize D B+1)

theorem lit_size {x : ℕ} (h : x ≤ 2^B) : Nat.clog 2 (x+1) ≤ B+1 := by
  apply Nat.clog_le_of_le_pow
  rw [pow_succ]
  have : 0 < 2^B := by positivity
  omega

theorem expression_size (hs : 0 < S) (ha : LocalBound fee S A) (hb : A ≤ 2^B)
    (Q warm : ℕ) (u : Cell D) :
    (expression fee (request Q S warm u)).size ≤ B+10 := by
  have hx := width_bounds Q hs u
  have ht := lit_size ((ha warm _ hx.1 hx.2).trans hb)
  rw [request]
  dsimp only
  split
  · change Nat.clog 2 (0+1)+1 ≤ B+10
    rw [show Nat.clog 2 (0+1) = 0 by decide]
    omega
  simp only [expression,Expr.size,show Nat.clog 2 (2+1) = 2 by decide]
  omega

theorem layer_size (hs : 0 < S) (ha : LocalBound fee S A) (hb : A ≤ 2^B)
    (Q D warm : ℕ) :
    size (block fee (layer Q S D warm)) ≤ rowSize D B := by
  have hu : ∀ j : Index D, (block fee (layer Q S D warm) j).size ≤ B+10 := by
    intro j
    simp only [block,layer,Vector.getElem_ofFn,Fin.eta]
    exact expression_size hs ha hb Q warm _
  rw [size]
  refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hu i)).trans_eq ?_
  simp [rowSize,Index]

theorem layer_weight (hs : 0 < S) (ha : LocalBound fee S A) (hb : A ≤ 2^B)
    (Q D warm : ℕ) :
    factor (block fee (layer Q S D warm)) ≤ weight D B := by
  have ht := layer_size hs ha hb Q D warm
  rw [factor,weight,show Fintype.card (Index D) = capacity D by simp [Index]]
  gcongr

def steps (fee : Fee) (l : List (Layer D)) :=
  (l.map fun a => instructions (block fee a) 1).sum

def bits (fee : Fee) (B : ℕ) (l : List (Layer D)) :=
  (l.map fun a => storage (block fee a) B).sum

theorem costs (hs : 0 < S) (ha : LocalBound fee S A) (hb : A ≤ 2^B)
    (Q D d warm : ℕ) :
    steps fee (script Q S D d warm) ≤ d * weight D B ∧
    bits fee B (script Q S D d warm) ≤ d * (weight D B * (B+1)) := by
  induction d generalizing warm with
  | zero => simp [steps,bits,script]
  | succ d ih =>
    have h := layer_weight hs ha hb Q D warm
    obtain ⟨hw,hb'⟩ := CoulombDynamics.Uniform.Machine.costs (block fee (layer Q S D warm)) 1 B
    rw [Nat.mul_one] at hw
    obtain ⟨hc,ht⟩ := ih (warm-1)
    simp only [steps,bits,script,List.map_append,List.map_cons,List.map_nil,List.sum_append,
      List.sum_cons,List.sum_nil,Nat.add_zero,Nat.succ_mul]
    exact ⟨Nat.add_le_add hc (hw.trans h),
      Nat.add_le_add ht (hb'.trans (Nat.mul_le_mul_right _ h))⟩

end CoulombDynamics.Partition.WidthCache
