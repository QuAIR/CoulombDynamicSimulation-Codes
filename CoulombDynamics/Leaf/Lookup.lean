module

public import CoulombDynamics.Leaf.CenterPath

/-!
# Selecting exactly one packed support

Endpoints are selected with replacement from a padded register. A
single final support test retains all assignments with the requested
packed image, including the two positions in a single record.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Frame

variable {ι α β V : Type*} [Fintype β] [DecidableEq β] [DecidableEq V]
  {k : ℕ} {pack : β → V} {s : Finset V}

def contributions (pack : β → V) (s : Finset V) (F : Table β ι k) :=
  ∑ e ∈ Finset.univ.filter (fun e : Finset β => e.image pack = s), onSupport F e

def admissible (pack : β → V) (s : Finset V) (k : ℕ) :=
  Finset.univ.filter fun w : Assignment β k => (touched w).image pack = s

@[simp] theorem mem_admissible {w : Assignment β k} :
    w ∈ admissible pack s k ↔ (touched w).image pack = s := by simp [admissible]

theorem contributions_eq (F : Table β ι k) :
    contributions pack s F = ∑ w ∈ admissible pack s k, F w := by
  unfold contributions onSupport assignments
  simp_rw [Finset.sum_filter (s := (Finset.univ : Finset (Assignment β k)))]
  rw [Finset.sum_comm]
  simp [admissible, Finset.sum_filter]

/-- A local lookup with padding. Surjectivity is needed only over the selected labels. -/
structure Lookup (α : Type*) (pack : β → V) (s : Finset V) where
  read : α → β
  valid : α → Prop
  complete : ∀ x, pack x ∈ s → ∃! i : α, valid i ∧ read i = x

namespace Lookup

variable (L : Lookup α pack s)

def unfoldWord (v : Assignment α k) : Assignment β k :=
  fun i => (L.read (v i).1, L.read (v i).2)

def validWord (v : Assignment α k) :=
  (∀ i, L.valid (v i).1 ∧ L.valid (v i).2) ∧ (touched (L.unfoldWord v)).image pack = s

omit [Fintype β] in
theorem left_mem {w : Assignment β k} (hw : (touched w).image pack = s) (i : Fin k) :
    pack (w i).1 ∈ s := by
  rw [← hw]
  exact Finset.mem_image_of_mem _ (mem_touched.mpr ⟨i, Or.inl rfl⟩)

omit [Fintype β] in
theorem right_mem {w : Assignment β k} (hw : (touched w).image pack = s) (i : Fin k) :
    pack (w i).2 ∈ s := by
  rw [← hw]
  exact Finset.mem_image_of_mem _ (mem_touched.mpr ⟨i, Or.inr rfl⟩)

omit [Fintype β] in
theorem injective {u v : Assignment α k} (hu : L.validWord u) (hv : L.validWord v)
    (h : L.unfoldWord u = L.unfoldWord v) : u = v := by
  funext i
  apply Prod.ext
  · exact (L.complete _ (left_mem hu.2 i)).unique ⟨(hu.1 i).1, rfl⟩
      ⟨(hv.1 i).1, congrArg Prod.fst (congrFun h.symm i)⟩
  · exact (L.complete _ (right_mem hu.2 i)).unique ⟨(hu.1 i).2, rfl⟩
      ⟨(hv.1 i).2, congrArg Prod.snd (congrFun h.symm i)⟩

omit [Fintype β] in
theorem lift {w : Assignment β k} (hw : (touched w).image pack = s) :
    ∃ v : Assignment α k, L.validWord v ∧ L.unfoldWord v = w := by
  choose a ha using fun i => (L.complete _ (left_mem hw i)).exists
  choose b hb using fun i => (L.complete _ (right_mem hw i)).exists
  let v : Assignment α k := fun i => (a i, b i)
  have hv : L.unfoldWord v = w := by
    funext i
    exact Prod.ext (ha i).2 (hb i).2
  exact ⟨v, ⟨fun i => ⟨(ha i).1,(hb i).1⟩, by rwa [hv]⟩, hv⟩

variable [Fintype α]

open scoped Classical in
theorem sum_valid (F : Table β ι k) :
    (∑ v : Assignment α k, if L.validWord v then F (L.unfoldWord v) else 0) =
      contributions pack s F := by
  rw [← Finset.sum_filter, contributions_eq]
  apply Finset.sum_bij (fun v _ => L.unfoldWord v)
  · exact fun v hv => mem_admissible.mpr (Finset.mem_filter.mp hv).2.2
  · exact fun _ hu _ hv => L.injective (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2
  · intro w hw
    obtain ⟨v,hv,he⟩ := L.lift (mem_admissible.mp hw)
    exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩, he⟩
  · intros; rfl

variable {γ : Type*} [Fintype γ] [DecidableEq ι] [Nonempty α] {a : ℝ}

def path {F : Table β ι k} (P : ∀ w, Scaled ι γ a (F w)) :
    Scaled ι (Assignment α k × γ) (((Fintype.card α : ℝ)^2)^k*a)
      (contributions pack s F) := by
  classical
  let Z (v : Assignment α k) := if L.validWord v then F (L.unfoldWord v) else 0
  let K (v : Assignment α k) : Scaled ι γ a (Z v) := by
    unfold Z
    split
    · exact P _
    · exact Scaled.zero _ _ _
  exact (Scaled.select K).cast (by simp [Assignment, sq]) (L.sum_valid F)

end Lookup
end CoulombDynamics.Leaf
