module

public import CoulombDynamics.Execution.Marginal
public import CoulombDynamics.Returns.Moments

/-!
# A measurement supported on the original binary wires

The subset need not be invariant under any permutation. Zero extension of
the observable permits illegal codes in the actual output. Only the two
ideal outputs are simplified to the logical observable.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Returns

open Matrix Fermion Execution
open scoped Classical

variable {n : ℕ} {D W ι : Type}

def groupWires (D : Type) (s : Finset (Fin n)) : (s × D) ↪ Data n D where
  toFun p := (p.1.val,p.2)
  inj' := fun _ _ h => Prod.ext (Subtype.ext (congrArg Prod.fst h)) (congrArg (fun x : Fin n × D => x.2) h)

def within (D : Type) (s : Finset (Fin n)) (i : s) : D ↪ s × D :=
  ⟨fun j => (i,j), fun _ _ h => congrArg Prod.snd h⟩

theorem place_sum {A B J : Type} (e : A ↪ B) (s : Finset J) (f : J → Operator A) :
    place e (∑ i ∈ s, f i) = ∑ i ∈ s, place e (f i) := by
  ext x y
  simp only [place_apply, Matrix.sum_apply, Finset.sum_mul]

theorem overwrite_record (e : ι ↪ Bits D) (x : Fin n → ι) (i : Fin n) (a : ι) :
    overwrite (cell D W i) (e a) (initial n W e x) =
      initial n W e (Function.update x i a) := by
  funext j
  rcases j with ⟨k,j⟩ | w
  · by_cases hk : k = i
    · subst k
      change overwrite (cell D W i) _ _ (cell D W i j) = _
      rw [overwrite_inside, initial_record, Function.update_self]
    · rw [overwrite_outside, initial_record, initial_record, Function.update_of_ne hk]
      exact fun ⟨_,he⟩ => hk (congrArg Prod.fst (Sum.inl.inj he)).symm
  · rw [overwrite_outside, initial_work, initial_work]
    rintro ⟨_,h⟩
    cases h

theorem overwrite_illegal (e : ι ↪ Bits D) (i : Fin n) (z : Bits (Wires n D W))
    (hz : z ∉ Set.range (initial n W e)) {a : ι} (ha : e a = z ∘ cell D W i)
    (b : Bits D) : overwrite (cell D W i) b z ∉ Set.range (initial n W e) := by
  rintro ⟨x,hx⟩
  apply hz
  refine ⟨Function.update x i a, ?_⟩
  rw [← overwrite_record, hx]
  apply bits_ext (cell D W i)
  · rw [overwrite_comp, ha]
  · rw [rest_overwrite, rest_overwrite]

variable [Fintype ι] [Fintype D] [DecidableEq D] [Fintype W] [DecidableEq W]

theorem record_action (e : ι ↪ Bits D) (X : Matrix ι ι ℂ) (i : Fin n)
    (ψ : (Fin n → ι) → ℂ) :
    place (cell D W i) (encoded e X) *ᵥ (encode (initial n W e) *ᵥ ψ) =
      encode (initial n W e) *ᵥ slot i X ψ := by
  funext z
  rw [place_mulVec]
  let f (b : Bits D) := (encode (initial n W e) *ᵥ ψ) (overwrite (cell D W i) b z)
  change (encoded e X *ᵥ f) (z ∘ cell D W i) = _
  rw [encoded, ← mulVec_mulVec, ← mulVec_mulVec]
  by_cases hz : z ∈ Set.range (initial n W e)
  · obtain ⟨x,rfl⟩ := hz
    have he : initial n W e x ∘ cell D W i = e (x i) := rfl
    rw [he, encode_on, encode_on]
    simp only [Matrix.mulVec, dotProduct, slot]
    refine Finset.sum_congr rfl fun a _ => ?_
    have ht : ((encode e)ᴴ *ᵥ f) a = ψ (Function.update x i a) := by
      rw [decode_apply]
      simp only [f, overwrite_record, encode_on]
    exact congrArg (X (x i) a * ·) ht
  · rw [encode_off _ _ hz]
    by_cases hs : z ∘ cell D W i ∈ Set.range e
    · obtain ⟨a,ha⟩ := hs
      have hf : f = 0 := funext fun b => encode_off _ _ (overwrite_illegal e i z hz ha b)
      rw [hf, mulVec_zero, mulVec_zero, mulVec_zero]
      rfl
    · exact encode_off e _ hs

def test (e : ι ↪ Bits D) (s : Finset (Fin n)) (X : Matrix ι ι ℂ) : Operator (s × D) :=
  ∑ i : s, place (within D s i) (encoded e X)

omit [DecidableEq D] in
theorem test_hermitian (e : ι ↪ Bits D) (s : Finset (Fin n))
    {X : Matrix ι ι ℂ} (hX : X.IsHermitian) : (test e s X).IsHermitian := by
  rw [IsHermitian, test, conjTranspose_sum]
  simp only [place_star, encoded_star, hX.eq]

theorem test_action (e : ι ↪ Bits D) (s : Finset (Fin n)) (X : Matrix ι ι ℂ)
    (ψ : (Fin n → ι) → ℂ) :
    place ((groupWires D s).trans (dataWires n D W)) (test e s X) *ᵥ
        (encode (initial n W e) *ᵥ ψ) =
      encode (initial n W e) *ᵥ sample s X ψ := by
  rw [test, place_sum, Matrix.sum_mulVec, sample, Matrix.mulVec_sum, ← Finset.sum_attach s]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [place_trans]
  exact record_action e X i.val ψ

omit [Fintype D] [Fintype W] in
theorem no_touch (p : Program (Wires n D W))
    (j : p.untouchedRecords × D) :
    (groupWires D p.untouchedRecords).trans (dataWires n D W) j ∉ p.support :=
  p.record_avoided j.1.property j.2

end CoulombDynamics.Returns
