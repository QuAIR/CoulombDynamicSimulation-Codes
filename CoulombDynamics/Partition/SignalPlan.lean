module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Partition.TagEncoding
public import CoulombDynamics.Partition.SelectorGates
public import CoulombDynamics.Partition.Conjugate

/-!
# Physical signal plans for internal and outer extrapolation

The test wires are the random coefficients, the interpolation label and
the two activation bits. Every original data bit is excluded from the test.
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition

open Execution Matrix ColorWord Function.Embedding

structure SignalPlan (K : ℕ) where
  coeff : Fin K → ℝ
  scale : ℝ
  nonneg : 0 ≤ scale
  fits : scale * (∑ i, |coeff i|) ≤ 1
  active : Probability

namespace SignalPlan

variable {D S α β : Type} {K Q B : ℕ}

def inner (hQ : 4 ≤ Q) : SignalPlan (innerCount Q) where
  coeff := Seed.BinaryField.weights Q
  scale := amplitude Q
  nonneg := by unfold amplitude; positivity
  fits := inner_selector_fits (inner_palette hQ).base (inner_palette hQ).count (by omega)
  active := Probability.forward Q (by omega)

def outer (hB : 2 ≤ B) (hK : 0 < K) : SignalPlan K where
  coeff i := weight B 64 K i.val
  scale := 1 / 2
  nonneg := by norm_num
  fits := outer_selector_fits hB hK
  active := ⟨1, by norm_num⟩

abbrev Joint (α S : Type) (K : ℕ) := ((α × Bits S) × (Fin K ⊕ Bool)) × Fin 4

abbrev Wires (D S : Type) (K : ℕ) := Tag.Wires (Register.Wires D S K)

abbrev Signal (S : Type) (K : ℕ) := ((S ⊕ Fin (K+1)) ⊕ Unit) ⊕ Unit

def blank (e : α ↪ Bits D) (S : Type) (K : ℕ) : α ↪ Bits (Wires D S K) :=
  Tag.blank (Register.blank e S K)

def joint (e : α ↪ Bits D) (S : Type) (K : ℕ) : Joint α S K ↪ Bits (Wires D S K) :=
  Tag.encodeTag (Register.signal e S K)

def includeData (e : α ↪ β) (S : Type) (K : ℕ) : Joint α S K ↪ Joint β S K :=
  ((e.prodMap (Function.Embedding.refl _)).prodMap (Function.Embedding.refl _)).prodMap
    (Function.Embedding.refl _)

def scope (D S : Type) (K : ℕ) : Signal S K ↪ Wires D S K :=
  sumMap (sumMap (sumMap inr (Function.Embedding.refl _)) (Function.Embedding.refl _))
    (Function.Embedding.refl _)

theorem blank_trans (e : α ↪ Bits D) (S : Type) (K : ℕ) :
    blank e S K = e.trans (blank (Function.Embedding.refl _) S K) := rfl

theorem joint_trans (e : α ↪ Bits D) (S : Type) (K : ℕ) :
    joint e S K = (includeData e S K).trans (joint (Function.Embedding.refl _) S K) := rfl

theorem blank_iff (x : Bits (Wires D S K)) :
    x ∘ scope D S K = 0 ↔ x ∈ Set.range (blank (Function.Embedding.refl _) S K) := by
  constructor
  · intro h
    refine ⟨fun i => x (.inl (.inl (.inl (.inl i)))), ?_⟩
    funext i
    rcases i with ((((i|s)|j)|u)|v)
    · rfl
    · exact (congrFun h (.inl (.inl (.inl s)))).symm
    · exact (congrFun h (.inl (.inl (.inr j)))).symm
    · exact (congrFun h (.inl (.inr u))).symm
    · exact (congrFun h (.inr v)).symm
  · rintro ⟨y,rfl⟩
    funext i
    rcases i with (((s|j)|u)|v) <;> rfl

variable (L : SignalPlan K) [Fintype S] [Address S]

def prepare (D S : Type) [Fintype S] [Address S] (upper : Bool) : Code (Wires D S K) :=
  Tag.add (Register.load D S (selectLaw L.coeff L.scale)
    (selectLaw_nonneg L.coeff L.scale L.nonneg L.fits)) L.active upper

theorem prepare_length (D S : Type) [Fintype S] [Address S] (upper : Bool) :
    (L.prepare D S upper).length = Fintype.card S + K + 2 := by
  rw [prepare, Tag.add_length, Register.load_length]
  omega

theorem prepare_depth (D S : Type) [Fintype S] [Address S] [DecidableEq D] [DecidableEq S] (upper : Bool) :
    RunsIn (Code.compile (L.prepare D S upper)) (K+2) :=
  Tag.add_depth _ _ _ (Register.load_depth _ _ _ _)

variable [DecidableEq S] [Fintype D] [DecidableEq D] [Fintype α] [DecidableEq α]

def input (α S : Type) [DecidableEq α] [Fintype S] [Address S] [DecidableEq S] (upper : Bool) :
    Matrix (Joint α S K) α ℂ :=
  tagged (doubleInput α (Bits S) L.coeff L.scale) L.active.val (if upper then 2 else 1)

theorem prepare_eval (e : α ↪ Bits D) (upper : Bool) :
    Code.eval (L.prepare D S upper) * encode (blank e S K) =
      encode (joint e S K) * L.input α S upper :=
  Tag.add_signal _ _ _ _ (Register.load_signal e _ _ L.nonneg L.fits) L.active upper

end SignalPlan

end CoulombDynamics.Partition
