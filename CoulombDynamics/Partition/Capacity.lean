module

public import CoulombDynamics.Partition.Batch
import Mathlib.Tactic.Linarith

/-!
# Capacity for an arbitrary list of disjoint recoveries

The hypotheses concern only the original local block encodings and the chosen
widths. The circuit is built from the same list on which the error sum is taken.
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition

open scoped Matrix Matrix.Norms.L2Operator Kronecker
open Real

/-- A local signal unitary and its two data-space specifications. -/
structure Item where
  data : Type
  signal : Type
  [dataFinite : Fintype data]
  [signalFinite : Fintype signal]
  [dataEq : DecidableEq data]
  [signalEq : DecidableEq signal]
  W : Matrix signal signal ℂ
  E : Matrix signal data ℂ
  M : Matrix data data ℂ
  U : Matrix data data ℂ
  width : ℕ

attribute [instance] Item.dataFinite Item.signalFinite Item.dataEq Item.signalEq

namespace Item

/-- The local input promises from Lemma 6. -/
def Valid (a h w : ℝ) (g : Item) : Prop :=
  g.Wᴴ * g.W = 1 ∧ g.Eᴴ * g.E = 1 ∧ g.Eᴴ * g.W * g.E = (a : ℂ) • g.M ∧
    g.Uᴴ * g.U = 1 ∧ ‖g.M - g.U‖ ≤ h ∧ (g.width : ℝ) ≤ w

def localError (g : Item) : ℝ := ‖g.M - g.U‖ * sqrt (3 + ‖g.M - g.U‖)

/-- The tensor product data space, retaining even the empty product. -/
def Data : List Item → Type
  | [] => Unit
  | g :: gs => g.data × Data gs

/-- Each item has its own signal and activation register. -/
def Joint : List Item → Type
  | [] => Unit
  | g :: gs => (g.signal × Fin 4) × Joint gs

instance dataFintype : (gs : List Item) → Fintype (Data gs)
  | [] => inferInstanceAs (Fintype Unit)
  | g :: gs =>
    letI := dataFintype gs
    inferInstanceAs (Fintype (g.data × Data gs))

instance jointFintype : (gs : List Item) → Fintype (Joint gs)
  | [] => inferInstanceAs (Fintype Unit)
  | g :: gs =>
    letI := jointFintype gs
    inferInstanceAs (Fintype ((g.signal × Fin 4) × Joint gs))

instance dataDecidable : (gs : List Item) → DecidableEq (Data gs)
  | [] => inferInstanceAs (DecidableEq Unit)
  | g :: gs =>
    letI := dataDecidable gs
    inferInstanceAs (DecidableEq (g.data × Data gs))

instance jointDecidable : (gs : List Item) → DecidableEq (Joint gs)
  | [] => inferInstanceAs (DecidableEq Unit)
  | g :: gs =>
    letI := jointDecidable gs
    inferInstanceAs (DecidableEq ((g.signal × Fin 4) × Joint gs))

/-- The empty product on a one-dimensional register. -/
def empty : Batch Unit Unit where
  input := 1
  target := 1
  call := 1
  afterFirst := 1
  beforeThird := 1
  load := fun _ => 0

theorem empty_bounds (a h w : ℝ) : Batch.Bounds empty a h w 0 0 := by
  have hm (p : ℝ) : HasMoment (1 : Matrix Unit Unit ℂ) (fun _ => 0) p w 0 := by
    intro t _
    simp [loadMoment, expLoad]
  constructor
  · simp [empty]
  · simp [empty]
  · simp [empty]
  · simp [empty]
  · simp [empty]
  · intro i; exact le_rfl
  · intro i j h; exact (h rfl).elim
  · exact hm _
  · simpa [Batch.second, empty] using hm (inverseShare a + h)
  · simpa [Batch.third, Batch.second, empty] using hm (forwardShare a + h)
  · simp [Batch.output, Batch.third, Batch.second, empty]

/-- Uncapped parallel product in the specified order. -/
def assemble (a : ℝ) : (gs : List Item) → Batch (Data gs) (Joint gs)
  | [] => empty
  | g :: gs => (Batch.single g.W g.E g.U a g.width).tensor (assemble a gs)

theorem assembled_bounds (gs : List Item) (a h w : ℝ) (ha : 1 / 2 ≤ a) (ha' : a ≤ 1)
    (hg : ∀ g ∈ gs, Valid a h w g) :
    Batch.Bounds (assemble a gs) a h w (gs.map width).sum (gs.map localError).sum := by
  induction gs with
  | nil => exact empty_bounds a h w
  | cons g gs ih =>
    obtain ⟨hw, he, hb, hu, herr, hv⟩ := hg g List.mem_cons_self
    have h1 := Batch.single_bounds g.W g.E g.M g.U a h w g.width ha ha' hw he hb hu herr hv
    have h2 := ih fun x hx => hg x (List.mem_cons_of_mem _ hx)
    simp only [List.map_cons, List.sum_cons]
    exact h1.tensor h2

/-- The actual three-round unitary on the whole joint space. -/
def reserved (gs : List Item) (a δ : ℝ) (S : ℕ) : Matrix (Joint gs) (Joint gs) ℂ :=
  (assemble a gs).capped a δ S

end Item

/-- Lemma 6, equation `eq:stablebudget`. The same three capacities are used
for every component of a superposition. The norm includes all signal registers. -/
theorem simultaneous_recovery (gs : List Item) (S : ℕ) (a h δ w : ℝ)
    (ha : 1 / 2 ≤ a) (ha' : a ≤ 1) (hh : 0 ≤ h) (hd : h < δ) (hw : 0 < w)
    (hs : (gs.map Item.width).sum ≤ S) (hg : ∀ g ∈ gs, Item.Valid a h w g) :
    (Item.reserved gs a δ S)ᴴ * Item.reserved gs a δ S = 1 ∧
    ‖Item.reserved gs a δ S * (Item.assemble a gs).input - (Item.assemble a gs).target‖ ≤
      6 * exp (-((δ - h) ^ 2 * S / w)) + (gs.map Item.localError).sum := by
  have hf := (forwardShare_bounds a ha ha').1
  have hi := inverseShare_eq a ha
  have hbatch := Item.assembled_bounds gs a h w ha ha' hg
  exact ⟨hbatch.capped_unitary δ S, hbatch.capped_error δ S hs (by linarith) (by linarith) hd hw⟩

/-- Same bound in the presence of an untouched arbitrary finite reference. -/
theorem simultaneous_recovery_reference (gs : List Item) (S : ℕ) (a h δ w : ℝ)
    (ha : 1 / 2 ≤ a) (ha' : a ≤ 1) (hh : 0 ≤ h) (hd : h < δ) (hw : 0 < w)
    (hs : (gs.map Item.width).sum ≤ S) (hg : ∀ g ∈ gs, Item.Valid a h w g)
    (R : Type*) [Fintype R] [DecidableEq R] :
    ‖(Item.reserved gs a δ S * (Item.assemble a gs).input) ⊗ₖ (1 : Matrix R R ℂ) -
      (Item.assemble a gs).target ⊗ₖ (1 : Matrix R R ℂ)‖ ≤
        6 * exp (-((δ - h) ^ 2 * S / w)) + (gs.map Item.localError).sum :=
  reference_error _ _ R (simultaneous_recovery gs S a h δ w ha ha' hh hd hw hs hg).2

end CoulombDynamics.Partition
