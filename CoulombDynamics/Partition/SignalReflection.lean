module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Partition.SignalPlan

/-!
# Physical reflections about the two tagged signal subspaces

The forward equality identifies the prepared columns. The adjoint equality
is proved separately entry by entry, retaining all unused binary data
words in the ambient space.
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.SignalPlan

open Matrix Execution
set_option synthInstance.maxSize 2048

variable {D S α β : Type} {K : ℕ} (L : SignalPlan K) [Fintype S] [Address S] [DecidableEq S]

def amplitudeAt (S : Type) [Fintype S] [Address S] [DecidableEq S]
    (upper : Bool) (j : Fin K ⊕ Bool) (k : Fin 4) : ℂ :=
  (if k = 0 then (Real.sqrt L.active.val : ℂ)
    else if k = (if upper then 2 else 1) then (Real.sqrt (1 - L.active.val) : ℂ) else 0) *
    (Real.sqrt (selectLaw L.coeff L.scale j) : ℂ) *
    (Real.sqrt (Fintype.card (Bits S) : ℝ)⁻¹ : ℂ)

theorem input_entry [DecidableEq α] (upper : Bool) (x y : α)
    (z : Bits S) (j : Fin K ⊕ Bool) (k : Fin 4) :
    L.input α S upper (((x,z),j),k) y =
      L.amplitudeAt S upper j k * (if x = y then 1 else 0) := by
  simp only [input, tagged, stack, of_apply, labelMap, amplitudeAt]
  split_ifs <;>
    simp_all [doubleInput, Partition.prepare, seedInput, stack, Matrix.one_apply] <;> ring

theorem input_adjoint [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : α ↪ β) (upper : Bool) :
    (L.input β S upper)ᴴ * encode (includeData e S K) =
      encode e * (L.input α S upper)ᴴ := by
  ext x y
  obtain ⟨⟨⟨a,z⟩,j⟩,k⟩ := y
  have he : includeData e S K (((a,z),j),k) = (((e a,z),j),k) := rfl
  simp only [Matrix.mul_apply, encode_apply, mul_ite, mul_zero, mul_one, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, he, Matrix.conjTranspose_apply, input_entry]
  rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
  · by_cases h : e a = x
    · subst x
      simp
    · simp [h, Ne.symm h]
  · intro i _ hi
    simp [hi.symm]

abbrev Work (S : Type) [Fintype S] [Address S] (K : ℕ) := Register.Scratch (Signal S K)

def reflect (D S : Type) [Fintype S] [Address S] (upper minus : Bool) :
    Code (Wires D S K ⊕ Work S K) :=
  Register.conjugate (scope D S K) (L.prepare D S upper) minus

theorem signal_count (S : Type) [Fintype S] [Address S] (K : ℕ) :
    Fintype.card (Signal S K) = Fintype.card S + K + 3 := by
  simp [Signal, Nat.add_assoc]

theorem work_count (S : Type) [Fintype S] [Address S] (K : ℕ) :
    Fintype.card (Work S K) = Fintype.card S + K + 4 := by
  change Fintype.card (Fin (Fintype.card (Signal S K) + 1)) = _
  rw [Fintype.card_fin, signal_count]

theorem reflect_length (D S : Type) [Fintype S] [Address S] (upper minus : Bool) :
    (L.reflect D S upper minus).length ≤ 12 * (Fintype.card S + K) + 41 := by
  have h := Register.conjugate_length (scope D S K) (L.prepare D S upper) minus
  rw [signal_count, prepare_length] at h
  rw [reflect]
  omega

omit [Fintype S] [DecidableEq S] in
theorem pullback {X Y Z T : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (r : Z ↪ Y) (k : Y ↪ X)
    (P : Matrix X T ℂ) (A : Matrix Y T ℂ) (h : P = encode k * A) :
    Pᴴ * encode (r.trans k) = Aᴴ * encode r := by
  rw [h, encode_trans, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (encode k)ᴴ,
    encode_isometry, Matrix.one_mul]

variable [Fintype D] [DecidableEq D] [Fintype α] [DecidableEq α]

theorem prepare_pullback (e : α ↪ Bits D) (upper : Bool) :
    (Code.eval (L.prepare D S upper) *
      encode (blank (Function.Embedding.refl _) S K))ᴴ * encode (joint e S K) =
    encode e * (L.input α S upper)ᴴ := by
  refine Eq.trans ?_ (L.input_adjoint (S := S) e upper)
  exact pullback (includeData e S K) (joint (Function.Embedding.refl (Bits D)) S K)
    _ _ (L.prepare_eval (S := S) (Function.Embedding.refl (Bits D)) upper)

def cleanJoint (e : α ↪ Bits D) (S : Type) [Fintype S] [Address S] (K : ℕ) :=
  (joint e S K).trans (pad (Wires D S K) (Work S K))

theorem reflect_eval (e : α ↪ Bits D) (upper minus : Bool) :
    Code.eval (L.reflect D S upper minus) * encode (cleanJoint e S K) =
      encode (cleanJoint e S K) * Register.signed minus (L.input α S upper) := by
  refine Register.conjugate_encoded _ _ blank_iff _ _ _ _ (encode e) ?_ (L.prepare_pullback e upper)
  rw [Matrix.mul_assoc, ← encode_trans, ← blank_trans, L.prepare_eval]

end CoulombDynamics.Partition.SignalPlan
