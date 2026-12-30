module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Partition.ArrayLogic
public import CoulombDynamics.Partition.Natural
public import CoulombDynamics.Partition.SignalPlan
public import CoulombDynamics.Partition.NodeBatch

/-!
# Decoding the physical control word of a group

The palette lookup returns zero on padding and on every unused binary
label. Activation and palette selection are distinct: the capacity test
charges an active tag even if the selected interpolation label is padding.
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.ControlWord

open Workspace Workspace.Network Execution ColorWord Natural
open scoped Classical

variable {S : Type} {K Q P N w : ℕ}

abbrev Name (S : Type) (K : ℕ) := (Bits S × (Fin K ⊕ Bool)) × Fin 4
abbrev Bus (S : Type) (K : ℕ) := SignalPlan.Signal S K

def key (S : Type) (K : ℕ) : Name S K ↪ Bits (Bus S K) :=
  Tag.encodeTag (Register.pair (Function.Embedding.refl _) (Wall.label K))

def seed (x : Bits (Bus S K)) : Bits S := Tag.data x ∘ Sum.inl
def label (x : Bits (Bus S K)) : Bits (Fin (K+1)) := Tag.data x ∘ Sum.inr
def tag (x : Bits (Bus S K)) : Fin 4 := (Tag.unpack _ x).2

theorem key_parts (j : Name S K) :
    seed (key S K j) = j.1.1 ∧ label (key S K j) = Wall.label K j.1.2 ∧
    tag (key S K j) = j.2 := by
  have h := (Tag.encodeTag_iff (Register.pair (Function.Embedding.refl _) (Wall.label K))
    (key S K j) j.1 j.2).mp rfl
  exact ⟨by rw [seed,h.1]; rfl, by rw [label,h.1]; rfl, h.2⟩

variable [Fintype S] [DecidableEq S]

def active (S : Type) [Fintype S] [DecidableEq S] (K : ℕ) : Network (Bus S K) Unit :=
  (bit (Tag.hi _)).negate.times (bit (Tag.lo _)).negate

theorem active_iff (x : Bits (Bus S K)) : (active S K).run x () = 1 ↔ tag x = 0 := by
  rw [active,run_times,run_negate,run_negate,run_bit,run_bit,tag,Tag.unpack_apply,Tag.digits_zero]
  rw [bit_and,bit_not,bit_not]
  have h (v : Bit) : v ≠ 1 ↔ v = 0 := by fin_cases v <;> decide
  simp only [h]

def identifies (S : Type) [Fintype S] [DecidableEq S] (i : Fin K) : Network (Bus S K) Unit :=
  same (Network.route (fun j => .inl (.inl (.inr j))))
    (constant _ (Wall.label K (.inl i)))

theorem identifies_iff (x : Bits (Bus S K)) (i : Fin K) :
    (identifies S i).run x () = 1 ↔ label x = Wall.label K (.inl i) := by
  rw [identifies,run_same]
  change (if label x = Wall.label K (.inl i) then (1:Bit) else 0) = 1 ↔ _
  split <;> simp_all

theorem matchesLabel (j : Name S K) (i : Fin K) :
    (identifies S i).run (key S K j) () = 1 ↔ Sum.inl i = j.1.2 := by
  rw [identifies_iff,(key_parts j).2.1,(Wall.label K).injective.eq_iff,eq_comm]

abbrev palette (Q : ℕ) (i : Fin (innerCount Q)) := colorNode (32*Q) (64*Q) i.val

theorem palette_high (hQ : 4 ≤ Q) (i : Fin (innerCount Q)) : palette Q i ≤ maxColors Q :=
  peak_le (by omega) (by omega) i

theorem palette_low (hQ : 4 ≤ Q) (i : Fin (innerCount Q)) : 32*Q ≤ palette Q i :=
  base_le (by omega) (by omega) _

def lookup (S : Type) [Fintype S] [DecidableEq S] (Q w : ℕ) :
    WordNet (Bus S (innerCount Q)) w :=
  Row.choose (identifies S) (fun i => Natural.literal _ w (palette Q i)) (Address.entries _)

theorem lookup_node (a : Bits S) (i : Fin (innerCount Q)) (t : Fin 4) :
    (lookup S Q w).run (key S _ ((a,.inl i),t)) = digits w (palette Q i) := by
  exact Row.choose_some _ _ _ _ i (by simp) (fun j => by rw [matchesLabel]; simp)

theorem lookup_padding (a : Bits S) (v : Bool) (t : Fin 4) :
    (lookup S Q w).run (key S _ ((a,.inr v),t)) = 0 := by
  exact Row.choose_none _ _ _ _ (fun j _ => by rw [Ne,matchesLabel]; simp)

theorem lookup_unused (x : Bits (Bus S (innerCount Q)))
    (h : ∀ i, label x ≠ Wall.label _ (.inl i)) : (lookup S Q w).run x = 0 :=
  Row.choose_none _ _ _ _ (fun j _ => mt (identifies_iff x j).mp (h j))

@[simp] theorem active_size (S : Type) [Fintype S] [DecidableEq S] (K : ℕ) :
    (active S K).size = 19 := by simp [active]

theorem identify_size (S : Type) [Fintype S] [DecidableEq S] (i : Fin K) :
    (identifies S i).size ≤ 26*(K+1)^2 + 156*(K+1) + 21 := by
  unfold identifies
  refine (size_same _ _).trans ?_
  rw [size_route,size_constant,Fintype.card_fin]
  omega

theorem lookup_size (S : Type) [Fintype S] [DecidableEq S] (Q w : ℕ) :
    (lookup S Q w).size ≤ w + innerCount Q *
      (26*(innerCount Q+1)^2 + 156*(innerCount Q+1) + 21 + w + w^2 + 28*w + 1) := by
  unfold lookup
  simpa only [Fintype.card_fin, Address.length] using
    Row.size_choose (identifies S) (fun i => Natural.literal _ w (palette Q i))
      (Address.entries _) (identify_size S) (b := w) (fun _ => by simp [Natural.literal])

end CoulombDynamics.Partition.ControlWord
