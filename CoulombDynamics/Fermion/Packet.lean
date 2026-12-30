module

public import CoulombDynamics.Fermion.TransferFacts

/-!
# Flat packets and their shifted overlaps

The spin label belongs to the support of a packet. An overlap counts
only pairs of legal records related by the given lattice transfer.
-/

@[expose] public section

noncomputable section

open Finset Matrix
open scoped ComplexConjugate
open CoulombDynamics.Model (Parameters Record Lattice idx orbitalPhase)

namespace CoulombDynamics.Fermion

variable {m g W : ℕ}

abbrev Support (m g : ℕ) := Finset (Record m g)

def packet (S : Support m g) (x : Record m g) : ℂ :=
  if x ∈ S then (Real.sqrt (S.card : ℝ) : ℂ)⁻¹ else 0

theorem packet_mem {S : Support m g} {x : Record m g} (h : packet S x ≠ 0) : x ∈ S := by
  by_contra hx
  exact h (by rw [packet, ite_eq_right hx])

theorem packet_pair (S : Support m g) (hS : 0 < S.card) : pair (packet S) (packet S) = 1 := by
  have h : (S.card : ℂ) ≠ 0 := by exact_mod_cast hS.ne'
  calc
    _ = ∑ x ∈ S, (S.card : ℂ)⁻¹ := by
      unfold pair
      rw [← Finset.sum_filter_of_ne (p := fun x => x ∈ S)
        (s := univ) (f := fun x => conj (packet S x) * packet S x)
        (fun x _ hx => packet_mem (right_ne_zero_of_mul hx))]
      simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
      refine Finset.sum_congr rfl fun x hx => ?_
      simp only [packet, ite_eq_left hx, map_inv₀, Complex.conj_ofReal, ← sq, inv_pow,
        ← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
    _ = 1 := by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ h]

theorem packet_disjoint {S T : Support m g} (h : Disjoint S T) (x : Record m g) :
    packet S x = 0 ∨ packet T x = 0 := by
  by_cases hx : x ∈ S
  · exact Or.inr (by rw [packet, ite_eq_right (Finset.disjoint_left.mp h hx)])
  exact Or.inl (by rw [packet, ite_eq_right hx])

theorem packet_narrow (S : Support m g) (hS : S.card = W ^ 3) : Narrow W (packet S) := by
  exact ⟨S, by omega, fun i hi => by rw [packet, ite_eq_right hi]⟩

theorem packet_mix_narrow {S T : Support m g} (hS : S.card = W ^ 3)
    (hT : T.card = W ^ 3) (z : ℂ) :
    Narrow W (halfRoot • (packet S + z • packet T)) := by
  refine ⟨S ∪ T, (Finset.card_union_le _ _).trans (by omega), ?_⟩
  intro i hi
  simp only [Finset.mem_union, not_or] at hi
  simp [packet, hi.1, hi.2]

def hits (v : Lattice) (S T : Support m g) : Finset (Record m g × Record m g) :=
  (S ×ˢ T).filter fun x => x.1.2 = x.2.2 ∧ idx x.1.1 = idx x.2.1 + v

@[simp] theorem mem_hits {v : Lattice} {S T : Support m g} {a b : Record m g} :
    (a,b) ∈ hits v S T ↔
    (a ∈ S ∧ b ∈ T) ∧ a.2 = b.2 ∧ idx a.1 = idx b.1 + v := by
  simp [hits]

def hitPhase (p : Parameters) (t : ℝ) (x : Record m g × Record m g) : ℂ :=
  orbitalPhase p (-t) x.1 * orbitalPhase p t x.2

theorem transfer_packets (p : Parameters) (t : ℝ) (v : Lattice) {S T : Support m g}
    (h : S.card = T.card) :
    transferElement p t v (packet S) (packet T) =
      (S.card : ℂ)⁻¹ * ∑ x ∈ hits v S T, hitPhase p t x := by
  have ht : (Real.sqrt (S.card : ℝ) : ℂ)⁻¹ * (Real.sqrt (T.card : ℝ) : ℂ)⁻¹ =
      (S.card : ℂ)⁻¹ := by
    rw [← h, ← sq, inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _),
      Complex.ofReal_natCast]
  rw [transfer_expansion, hits, Finset.sum_filter, Finset.sum_product]
  simp only [Finset.mul_sum]
  rw [← Finset.sum_filter_of_ne (p := fun a => a ∈ S) (s := univ)]
  · rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [← Finset.sum_filter_of_ne (p := fun b => b ∈ T) (s := univ)]
    · rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
      refine Finset.sum_congr rfl fun b hb => ?_
      simp only [packet, ite_eq_left ha, ite_eq_left hb, map_inv₀, Complex.conj_ofReal,
        Model.singleShift_apply, hitPhase, ← ht]
      split <;> ring
    · intro b _ hb
      exact packet_mem (right_ne_zero_of_mul (right_ne_zero_of_mul hb))
  · intro a _ ha
    obtain ⟨b, _, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
    exact packet_mem (fun h => hb (by rw [h, map_zero, zero_mul]))

end CoulombDynamics.Fermion
