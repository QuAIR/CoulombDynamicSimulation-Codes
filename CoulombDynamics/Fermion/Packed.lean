module

public import CoulombDynamics.Fermion.Packing

/-!
# Determinants from a packing

The first `k` slots are flat packets. The remaining slots are distinct
plane waves outside every packet. The selected packets and their empty
companions satisfy the support hypotheses of the quadratic bound.
-/

@[expose] public section

noncomputable section

open Finset
open CoulombDynamics.Model (Record Lattice)

namespace CoulombDynamics.Fermion

variable {m n g k M W : ℕ} {s : Fin g} {o w : Lattice}

theorem Apart.disjoint (ha : Apart W o w) (m : ℕ) (s : Fin g) :
    Disjoint (box m s o W) (box m s w W) := by
  obtain ⟨i,hi⟩ := ha
  simp only [pitch, Nat.cast_ofNat] at hi
  exact box_disjoint m s ⟨i, by omega⟩

theorem Apart.disjoint_adjacent (ha : Apart W o w) (m : ℕ) (s : Fin g) :
    Disjoint (box m s o W) (box m s (adjacent w W) W) := by
  obtain ⟨i,hi⟩ := ha
  simp only [pitch, Nat.cast_ofNat] at hi
  refine box_disjoint m s ⟨i, ?_⟩
  unfold adjacent
  split <;> omega

theorem Apart.adjacent (ha : Apart W o w) :
    Apart W (adjacent o W) (adjacent w W) := by
  obtain ⟨i,hi⟩ := ha
  refine ⟨i, ?_⟩
  unfold Fermion.adjacent
  omega

theorem packets_normalized (S : Fin n → Support m g) (h : ∀ i, 0 < (S i).card)
    (hd : ∀ i j, i ≠ j → Disjoint (S i) (S j)) :
    OrthonormalList (fun i => packet (S i)) := by
  unfold OrthonormalList
  ext i j
  rw [gram_apply, Matrix.one_apply]
  split
  · subst j
    exact packet_pair _ (h i)
  rename_i hij
  refine Finset.sum_eq_zero fun x _ => ?_
  rcases packet_disjoint (hd i j hij) x with he | he <;> simp [he]

theorem packet_single (a : Record m g) : packet {a} = basis a := by
  funext i
  simp [packet]

namespace Packing

variable (P : Packing n m g k M W)

def main (a : Fin k) := box m P.spin (P.corner a) W

def spare (a : Fin k) := box m P.spin (adjacent (P.corner a) W) W

def taken (i : Fin n) : Support m g :=
  if hi : i.val < k then P.main ⟨i.val,hi⟩ else {P.spectator i}

theorem main_card (a : Fin k) : (P.main a).card = W^3 := ((P.inside a).mono P.cutoff).card _

theorem spare_card (a : Fin k) : (P.spare a).card = W^3 := ((P.neighbor a).mono P.cutoff).card _

theorem taken_card (i : Fin n) : 0 < (P.taken i).card ∧ (P.taken i).card ≤ W^3 := by
  have hp := (pow_pos P.width_pos 3)
  unfold taken
  split
  · rw [P.main_card]
    exact ⟨hp,le_rfl⟩
  rw [Finset.card_singleton]
  exact ⟨Nat.one_pos,hp⟩

theorem main_outside (i : Fin n) (j : Fin k) : P.spectator i ∉ P.main j :=
  fun h => P.outside i (((P.inside j).mono P.cutoff).subset _ h)

theorem spare_outside (i : Fin n) (j : Fin k) : P.spectator i ∉ P.spare j :=
  fun h => P.outside i (((P.neighbor j).mono P.cutoff).subset _ h)

theorem taken_disjoint (i j : Fin n) (hij : i ≠ j) : Disjoint (P.taken i) (P.taken j) := by
  unfold taken
  split <;> split
  · exact (P.apart _ _ (fun he => hij (Fin.ext (congrArg (@Fin.val k) he)))).disjoint _ _
  · exact disjoint_singleton_right.mpr (P.main_outside _ _)
  · exact disjoint_singleton_left.mpr (P.main_outside _ _)
  simp [P.spectator.injective.eq_iff, hij]

theorem spare_disjoint (a b : Fin k) (hab : a ≠ b) : Disjoint (P.spare a) (P.spare b) :=
  (P.apart a b hab).adjacent.disjoint _ _

theorem main_spare (a b : Fin k) : Disjoint (P.main a) (P.spare b) := by
  by_cases h : a = b
  · subst b
    exact box_adjacent_disjoint _ _ _ _
  exact (P.apart a b h).disjoint_adjacent _ _

theorem taken_spare (i : Fin n) (a : Fin k) : Disjoint (P.taken i) (P.spare a) := by
  unfold taken
  split
  · exact P.main_spare _ _
  exact disjoint_singleton_left.mpr (P.spare_outside _ _)

def detector : Companions n m g k where
  occ i := packet (P.taken i)
  emp a := packet (P.spare a)
  index := Fin.castLEEmb P.count
  normalized := packets_normalized _ (fun i => (P.taken_card i).1) P.taken_disjoint
  empty_normalized := packets_normalized _ (fun i => by
    rw [P.spare_card]; exact pow_pos P.width_pos _) P.spare_disjoint
  separated i a := packet_disjoint (P.taken_spare i a)

theorem active (a : Fin k) : P.detector.active a = packet (P.main a) := by
  change packet (P.taken (Fin.castLE P.count a)) = _
  simp [taken, a.isLt]

theorem idle {i : Fin n} (hi : ∀ a, P.detector.index a ≠ i) :
    P.detector.occ i = basis (P.spectator i) := by
  have h : ¬ i.val < k := fun he => hi ⟨_,he⟩ (Fin.ext rfl)
  change packet (P.taken i) = _
  rw [taken, dite_eq_right h, packet_single]

theorem fits : P.detector.Fits W := by
  constructor
  · intro i
    have := (P.taken_card i).2
    exact ⟨P.taken i, by omega, fun x hx => by
      change packet (P.taken i) x = _
      rw [packet, ite_eq_right hx]⟩
  intro a z
  rw [Companions.mix, P.active]
  exact packet_mix_narrow (P.main_card a) (P.spare_card a) z

end Packing

end CoulombDynamics.Fermion
