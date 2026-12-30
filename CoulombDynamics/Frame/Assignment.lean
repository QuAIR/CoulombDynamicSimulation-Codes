module

public import CoulombDynamics.Frame.Local
public import CoulombDynamics.Frame.Crossing
public import CoulombDynamics.Frame.EntryBound
public import CoulombDynamics.Frame.Support

/-!
# Assignments of edges and their support

A degree-k expression has k oriented edge slots. Complete commutators
are grouped before expanding signs. The assignment includes rejected and
disconnected cases, whose value is zero. The number of assignments at
one fixed support depends only on the cardinality of that support.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Frame

open Matrix
open scoped Matrix.Norms.L2Operator


abbrev Assignment (α : Type*) (k : ℕ) := Fin k → α × α
abbrev Table (α ι : Type*) (k : ℕ) := Assignment α k → Matrix ι ι ℂ

variable {α ι β τ : Type*} {k l : ℕ}

def touched [DecidableEq α] (w : Assignment α k) :=
  Finset.univ.biUnion fun j => {(w j).1, (w j).2}

theorem mem_touched [DecidableEq α] {a : α} {w : Assignment α k} :
    a ∈ touched w ↔ ∃ j, a = (w j).1 ∨ a = (w j).2 := by simp [touched]

theorem touched_one [DecidableEq α] (w : Assignment α 1) :
    touched w = {(w 0).1, (w 0).2} := by
  ext a
  simp [mem_touched]

theorem touched_append [DecidableEq α] (v : Assignment α k) (w : Assignment α l) :
    touched (Fin.append v w) = touched v ∪ touched w := by
  ext a
  simp only [Finset.mem_union, mem_touched]
  constructor
  · rintro ⟨j, hj⟩
    cases j using Fin.addCases with
    | left i => exact Or.inl ⟨i, by simpa using hj⟩
    | right i => exact Or.inr ⟨i, by simpa using hj⟩
  · rintro (⟨i, hi⟩ | ⟨i, hi⟩)
    · exact ⟨Fin.castAdd l i, by simpa using hi⟩
    · exact ⟨Fin.natAdd k i, by simpa using hi⟩

/-- Strictly canonical label sets, before throwing away zero terms. -/
def assignments [Fintype α] [DecidableEq α] (s : Finset α) (k : ℕ) :=
  Finset.univ.filter fun w : Assignment α k => touched w = s

@[simp] theorem mem_assignments [Fintype α] [DecidableEq α] {s : Finset α} {w : Assignment α k} :
    w ∈ assignments s k ↔ touched w = s := by simp [assignments]

theorem count_assignments [Fintype α] [DecidableEq α] (s : Finset α) (k : ℕ) :
    (assignments s k).card ≤ (s.card^2)^k := by
  have h₁ (w : ↥(assignments s k)) (j : Fin k) : (w.val j).1 ∈ s := by
    have hv : (w.val j).1 ∈ touched w.val := mem_touched.mpr ⟨j, Or.inl rfl⟩
    rwa [mem_assignments.mp w.property] at hv
  have h₂ (w : ↥(assignments s k)) (j : Fin k) : (w.val j).2 ∈ s := by
    have hv : (w.val j).2 ∈ touched w.val := mem_touched.mpr ⟨j, Or.inr rfl⟩
    rwa [mem_assignments.mp w.property] at hv
  let f : ↥(assignments s k) → Assignment ↥s k :=
    fun w j => (⟨(w.val j).1, h₁ w j⟩, ⟨(w.val j).2, h₂ w j⟩)
  have hf : Function.Injective f := by
    intro w v he
    apply Subtype.ext
    funext j
    have hj := congrFun he j
    exact Prod.ext (congrArg (fun b : ↥s × ↥s => b.1.val) hj)
      (congrArg (fun b : ↥s × ↥s => b.2.val) hj)
  simpa only [Assignment, endpoint_count, Fintype.card_coe] using Fintype.card_le_of_injective f hf

/-- A commutator indexed by the concatenation of the two assignment lists. -/
def joinTable [Fintype ι] (F : Table α ι k) (G : Table α ι l) : Table α ι (k + l) :=
  fun w => let u := (Fin.appendEquiv k l).symm w
           bracket (F u.1) (G u.2)

theorem joinTable_append [Fintype ι] (F : Table α ι k) (G : Table α ι l)
    (v : Assignment α k) (w : Assignment α l) :
    joinTable F G (Fin.append v w) = bracket (F v) (G w) := by
  change joinTable F G (Fin.appendEquiv k l (v, w)) = _
  simp only [joinTable, Equiv.symm_apply_apply]

theorem sum_joinTable [Fintype α] [Fintype ι] (F : Table α ι k) (G : Table α ι l) :
    ∑ w, joinTable F G w = bracket (∑ v, F v) (∑ u, G u) := by
  rw [← Equiv.sum_comp (Fin.appendEquiv k l) (joinTable F G), Fintype.sum_prod_type,
    bracket_sum_left]
  simp only [joinTable, Equiv.symm_apply_apply, bracket_sum_right]

theorem forall_append {P : Assignment α (k + l) → Prop}
    (hp : ∀ v : Assignment α k, ∀ w : Assignment α l, P (Fin.append v w)) :
    ∀ u, P u := by
  intro u
  obtain ⟨⟨v, w⟩, rfl⟩ := (Fin.appendEquiv k l).surjective u
  exact hp v w

/-- Locality and connected support for a single assignment. -/
structure OnAssignment [DecidableEq α] (label : τ → α) (w : Assignment α k)
    (X : Matrix (τ → β) (τ → β) ℂ) : Prop where
  supported : Supported label (touched w) X
  size : X ≠ 0 → 2 ≤ (touched w).card ∧ (touched w).card ≤ k + 1

namespace OnAssignment

variable [DecidableEq α] {label : τ → α} {v : Assignment α k} {w : Assignment α l}
  {X Y : Matrix (τ → β) (τ → β) ℂ}

theorem map (h : OnAssignment label v X) (hs : Supported label (touched v) Y)
    (hz : X = 0 → Y = 0) : OnAssignment label v Y :=
  ⟨hs, fun hy => h.size (mt hz hy)⟩

theorem sum {η : Type*} {s : Finset η} {F : η → Matrix (τ → β) (τ → β) ℂ}
    (h : ∀ i ∈ s, OnAssignment label v (F i)) :
    OnAssignment label v (∑ i ∈ s, F i) := by
  refine ⟨Supported.sum (fun i hi => (h i hi).supported), ?_⟩
  intro hz
  obtain ⟨i, hi, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
  exact (h i hi).size hne

theorem smul (h : OnAssignment label v X) (c : ℝ) : OnAssignment label v (c • X) := by
  have hs := h.supported.smul (c : ℂ)
  have he : (c : ℂ) • X = c • X := by ext; simp [Complex.real_smul]
  rw [he] at hs
  exact h.map hs fun hz => by rw [hz, smul_zero]

variable [Fintype τ] [DecidableEq τ] [Fintype β]

theorem join (h : OnAssignment label v X) (g : OnAssignment label w Y) :
    OnAssignment label (Fin.append v w) (bracket X Y) := by
  constructor
  · rw [touched_append]
    exact h.supported.bracket g.supported
  · intro hn
    have hx : X ≠ 0 := fun hx => hn (by simp [hx, bracket])
    have hy : Y ≠ 0 := fun hy => hn (by simp [hy, bracket])
    obtain ⟨h₁, h₂⟩ := h.size hx
    have h₃ := (g.size hy).2
    have hdis : ¬Disjoint (touched v) (touched w) :=
      fun hd => hn (h.supported.bracket_zero g.supported hd)
    have hi := Finset.card_pos.mpr (Finset.not_disjoint_iff_nonempty_inter.mp hdis)
    have hc := Finset.card_union_add_card_inter (touched v) (touched w)
    rw [touched_append]
    exact ⟨h₁.trans (Finset.card_le_card Finset.subset_union_left), by omega⟩

end OnAssignment
end CoulombDynamics.Frame
