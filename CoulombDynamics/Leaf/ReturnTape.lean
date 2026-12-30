module

public import CoulombDynamics.Leaf.ReturnSyntax
public import CoulombDynamics.Leaf.High
public import CoulombDynamics.Leaf.ReturnCollision

/-!
# Reversal on fixed degree tapes

Position codes, dyadic shell numbers, control words and padding stay in
place. The same two bit positions are toggled in every token.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Frame CoulombDynamics.Execution

variable {ι α β τ ρ V : Type*} {N m J q k : ℕ} {a b : ℝ}
  {X : Matrix ι ι ℂ} {pack : β → V} {s : Finset V}

def toggleToken : Token m J q → Token m J q :=
  Prod.map id (Prod.map id (Prod.map flipBit toggleStage))

def toggleTape (x : Tapes m J q k) : Tapes m J q k := fun i => toggleToken (x i)

def togglePaths : Paths m J q → Paths m J q := Prod.map id toggleTape

@[simp] theorem toggleTape_twice (x : Tapes m J q k) : toggleTape (toggleTape x) = x := by
  funext i
  simp [toggleTape,toggleToken,Prod.map]

theorem extend_toggle (hk : k ≤ q) (x : Tapes m J q (q-k) × Tapes m J q k) :
    extendTapes m J q k hk (Prod.map toggleTape toggleTape x) =
      toggleTape (extendTapes m J q k hk x) := by
  have h : (Fin.appendEquiv (q-k) k) (Prod.map toggleTape toggleTape x) =
      toggleTape (Fin.appendEquiv _ _ x) := by
    funext i
    cases i using Fin.addCases <;> simp [toggleTape]
  unfold extendTapes
  rw [Equiv.trans_apply, h]
  rfl

theorem Scaled.Returns.extendTapes [DecidableEq ι]
    {B : Scaled ι (Assignment (Position q) k × Coins m J q k) a X}
    (h : B.Returns (Prod.map id toggleSyntax)) (hk : k ≤ q) :
    (B.extendTapes hk).Returns toggleTape :=
  ((h.rename (interleave _ _ _ _) toggleTape (fun _ => rfl)).unused toggleTape).rename
    _ _ (extend_toggle hk)

theorem Scaled.Returns.degree [DecidableEq ι] [Fintype α] [Nonempty α] [DecidableEq α]
    (hq : 1 ≤ q) {F : ℕ → Matrix ι ι ℂ} {P : ∀ j, j < q → Scaled ι α a (F j)}
    {f : α → α} (h : ∀ j hj, (P j hj).Returns f) :
    (Scaled.degree hq P).Returns (Prod.map id f) := by
  let : NeZero q := ⟨by omega⟩
  unfold Scaled.degree
  apply Scaled.Returns.cast
  apply Scaled.Returns.binarySelect
  intro i
  exact h _ _

theorem Scaled.Returns.inPicture [Fintype α] [DecidableEq ι] [Fintype ι]
    {f : α → α} {B : Scaled ι α a X} (h : B.Returns f) (E : ι → ℝ) (d t : ℝ) :
    (B.inPicture E d t).Returns f := by
  unfold Scaled.inPicture
  apply Scaled.Returns.cast
  apply Scaled.Returns.factor
  apply Scaled.Returns.attenuate
  apply h.filter
  intro i j _ he
  simpa [he] using gapPhase_norm d t (E i - E j)

variable [Fintype β] [DecidableEq β] [DecidableEq V]

theorem Lookup.returns_path [DecidableEq ι] [Fintype α] [Nonempty α] (L : Lookup α pack s)
    {γ : Type*} [Fintype γ] {F : Table β ι k} {P : ∀ w, Scaled ι γ a (F w)}
    {f : γ → γ} (h : ∀ w, (P w).Returns f) :
    (L.path P).Returns (Prod.map id f) := by
  classical
  unfold Lookup.path
  apply Scaled.Returns.cast
  apply Scaled.Returns.select
  intro v
  split
  next hv =>
    simp only [id,Scaled.Returns]
    erw [Scaled.path_mpr _ _ (ite_eq_left hv)]
    exact h _
  next hv =>
    simp only [id,Scaled.Returns]
    erw [Scaled.path_mpr _ _ (ite_eq_right hv)]
    exact Channel.Retraces.zero _ _ _

variable [Fintype τ] [DecidableEq τ] [Fintype ρ]
  {label : τ → β} {skew : Bool} {Y : Matrix (τ → ρ) (τ → ρ) ℂ}
  {F : Table β (τ → ρ) k} [DecidableEq ρ]

theorem returns_degreeBlock {c : ℝ} (hc : 0 < c) (L : Lookup (Position q) pack s)
    (h : TableLaw label F Y b skew)
    {P : ∀ w, Scaled (τ → ρ) (Coins m J q k) (c * (4 * rate m J (chosenScale N m J q))^k)
      (F w)} (hp : ∀ w, (P w).Returns toggleSyntax)
    (hN : 1 ≤ N) (hq : 32 ≤ q) (hJ : 1 ≤ J) (hk : k ≤ q) :
    (degreeBlock hc L h P hN hq hJ hk).Returns toggleTape := by
  simp only [degreeBlock]
  split
  · apply Scaled.Returns.relax
    apply Scaled.Returns.cast
    exact (L.returns_path hp).extendTapes hk
  · apply Scaled.Returns.cast
    apply Scaled.Returns.zero

end CoulombDynamics.Leaf
