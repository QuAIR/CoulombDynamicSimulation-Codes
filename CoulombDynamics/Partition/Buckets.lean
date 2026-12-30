module

public import CoulombDynamics.Partition.LeafContract
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Interval.Finset.Fin

/-!
# Stable bucket order and the prefix ranks used for physical routing
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.Window

open ColorWord Finset
open scoped Matrix.Norms.L2Operator Classical

variable {n m g N w Q P b W : ℕ} {σ V : Type} {ξ T : ℝ}

namespace Bucket

variable (c : Fin W → ZMod b) (j : ZMod b)

def order : Fin (Load.count c j) ↪o Fin W :=
  (Load.records c j).orderEmbOfFin rfl

theorem color (i : Fin (Load.count c j)) : c (order c j i) = j :=
  (mem_filter.mp ((Load.records c j).orderEmbOfFin_mem rfl i)).2

theorem exists_index {i : Fin W} (h : c i = j) : ∃ q, order c j q = i := by
  change i ∈ Set.range ((Load.records c j).orderEmbOfFin rfl)
  rw [range_orderEmbOfFin]
  exact mem_filter.mpr ⟨mem_univ _,h⟩

def equiv : Fin (Load.count c j) ≃ Fiber c j :=
  Equiv.ofBijective (fun i => ⟨order c j i, color c j i⟩) (by
    refine ⟨fun i k h => (order c j).injective (congrArg (fun u : Fiber c j => u.val) h), ?_⟩
    intro x
    obtain ⟨i,hi⟩ := exists_index c j x.property
    exact ⟨i,Subtype.ext hi⟩)

def preceding (i : Fin W) := ((Load.records c j).filter (· < i)).card

theorem preceding_order (i : Fin (Load.count c j)) :
    preceding c j (order c j i) = i.val := by
  have he : ((Finset.Iio i).map (order c j).toEmbedding) =
      (Load.records c j).filter (· < order c j i) := by
    ext k
    rw [mem_map, mem_filter]
    constructor
    · rintro ⟨q,hq,rfl⟩
      exact ⟨mem_filter.mpr ⟨mem_univ _,color c j q⟩,
        (order c j).strictMono (mem_Iio.mp hq)⟩
    · rintro ⟨hk,hki⟩
      obtain ⟨q,rfl⟩ := exists_index c j (mem_filter.mp hk).2
      exact ⟨q,mem_Iio.mpr ((order c j).lt_iff_lt.mp hki),rfl⟩
  rw [preceding, ← he, card_map, Fin.card_Iio]

theorem preceding_lt (i : Fin W) (hi : c i = j) : preceding c j i < Load.count c j := by
  obtain ⟨q,rfl⟩ := exists_index c j hi
  rw [preceding_order]
  exact q.isLt

theorem order_preceding (i : Fin W) (hi : c i = j) :
    order c j ⟨preceding c j i, preceding_lt c j i hi⟩ = i := by
  obtain ⟨q,rfl⟩ := exists_index c j hi
  exact congrArg (order c j) (Fin.ext (preceding_order c j q))

def bit (i : ℕ) : ℕ := if h : i < W then if c ⟨i,h⟩ = j then 1 else 0 else 0

theorem bit_sum (k : ℕ) : (∑ i ∈ range k, bit c j i) =
    ((Load.records c j).filter fun i => i.val < k).card := by
  let s := (Load.records c j).filter fun i => i.val < k
  have he : ∀ i ∈ range k, bit c j i = if i ∈ s.map Fin.valEmbedding then 1 else 0 := by
    intro i hik
    by_cases hi : i < W
    · have hm : i ∈ s.map Fin.valEmbedding ↔ c ⟨i,hi⟩ = j := by
        rw [mem_map]
        constructor
        · rintro ⟨u,hu,rfl⟩
          exact (mem_filter.mp (mem_filter.mp hu).1).2
        · intro h
          exact ⟨⟨i,hi⟩,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,h⟩,mem_range.mp hik⟩,rfl⟩
      simp [bit,hi,hm]
    have hm : i ∉ s.map Fin.valEmbedding := by
      intro h
      obtain ⟨u,_,rfl⟩ := mem_map.mp h
      exact hi u.isLt
    simp [bit,hi,hm]
  have hs : s.map Fin.valEmbedding ⊆ range k := by
    intro i hi
    obtain ⟨u,hu,rfl⟩ := mem_map.mp hi
    exact mem_range.mpr (mem_filter.mp hu).2
  rw [sum_congr rfl he, ← Finset.sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hs,
    sum_const, card_map, smul_eq_mul, mul_one]

theorem bit_total {k : ℕ} (hk : W ≤ k) : (∑ i ∈ range k, bit c j i) = Load.count c j := by
  rw [bit_sum, filter_true_of_mem (fun i _ => i.isLt.trans_le hk)]
  rfl

theorem bit_rank (i : Fin W) (hi : c i = j) :
    (∑ t ∈ range (i.val+1), bit c j t) = preceding c j i + 1 := by
  rw [sum_range_succ,bit_sum]
  have hb : bit c j i.val = 1 := by simp [bit,hi]
  rw [hb]
  rfl

end Bucket

namespace Span

variable [NeZero b] (p : Span V) (c : Fin p.count → ZMod b) (j : ZMod b)

def bucket : Span V where
  count := Load.count c j
  den := p.den * b
  positive := Nat.mul_pos p.positive (NeZero.pos b)
  e := (Bucket.order c j).toEmbedding.trans p.e

theorem bucket_slots (N : ℕ) : (p.bucket c j).slots N = p.slots N / b := by
  exact (Nat.div_div_eq_div_mul _ _ _).symm

theorem bucket_nominal (N : ℕ) : (p.bucket c j).nominal N = p.nominal N / b := by
  simp [bucket,nominal,div_div]

theorem bucket_range {v : V} :
    v ∈ Set.range (p.bucket c j).e ↔ ∃ i, p.e i = v ∧ c i = j := by
  constructor
  · rintro ⟨q,rfl⟩
    exact ⟨Bucket.order c j q,rfl,Bucket.color c j q⟩
  rintro ⟨i,rfl,hi⟩
  obtain ⟨q,rfl⟩ := Bucket.exists_index c j hi
  exact ⟨q,rfl⟩

end Span

end CoulombDynamics.Partition.Window
