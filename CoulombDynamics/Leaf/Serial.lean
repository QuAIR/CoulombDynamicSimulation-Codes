module

public import CoulombDynamics.Leaf.BuildDress
public import CoulombDynamics.Leaf.WalkGroup

/-!
# Checking the exact support from position codes

When the selected records form a roster, it suffices to check
that all endpoints are present and every row index occurs.
This test is independent of the total number of physical labels.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator

open CoulombDynamics.Model CoulombDynamics.Frame
open scoped Classical


namespace Lookup
variable {β V : Type*} {q k W : ℕ} {pack : β → V} {t : Finset V}
  {L : Lookup (Position q) pack t}

def Serial (L : Lookup (Position q) pack t) :=
  ∃ order : Fin t.card ≃ ↥t, ∀ i, L.valid i → ∃ h : i.1.val < t.card,
    pack (L.read i) = (order ⟨i.1.val,h⟩).val

theorem serial (C : Catalog β V) (e : Fin W ↪ V) (s : Finset (Fin W)) (hs : s.card ≤ q+1) :
    (C.lookup e s hs).Serial := by
  refine ⟨rosterOrder e s,?_⟩
  intro i
  let read : Option β := if h : i.1.val < (s.map e).card then
    C.decode (rosterOrder e s ⟨i.1.val,h⟩).val i.2 else none
  change read.isSome → ∃ h : i.1.val < (s.map e).card,
    C.pack (read.getD C.fallback) = (rosterOrder e s ⟨i.1.val,h⟩).val
  unfold read
  split
  next h =>
    cases hr : C.decode _ _ with
    | none => simp
    | some b => exact fun _ => ⟨h,((C.correct _ _ _).mp hr).1⟩
  · simp

theorem Serial.mem (h : L.Serial) {i : Position q} (hi : L.valid i) : pack (L.read i) ∈ t := by
  obtain ⟨o,ho⟩ := h
  obtain ⟨_,he⟩ := ho i hi
  rw [he]
  exact Subtype.property _

variable [DecidableEq β] [DecidableEq V]

theorem Serial.word (h : L.Serial) (v : Assignment (Position q) k) :
    L.validWord v ↔ (∀ i, L.valid (v i).1 ∧ L.valid (v i).2) ∧
      ∀ j, j < t.card → ∃ i, (v i).1.1.val = j ∨ (v i).2.1.val = j := by
  obtain ⟨o,ho⟩ := h
  have he (i : Position q) (hi : L.valid i) (j : Fin t.card) :
      pack (L.read i) = (o j).val ↔ i.1.val = j.val := by
    obtain ⟨hl,hv⟩ := ho i hi
    rw [hv,Subtype.val_inj,o.injective.eq_iff,Fin.ext_iff]
  refine and_congr_right (fun hv => ?_)
  constructor
  · intro ht j hj
    have hm := (o ⟨j,hj⟩).property
    obtain ⟨x,hx,hj'⟩ := Finset.mem_image.mp ((Finset.ext_iff.mp ht _).mpr hm)
    obtain ⟨i,rfl|rfl⟩ := mem_touched.mp hx
    · exact ⟨i,.inl ((he _ (hv i).1 _).mp hj')⟩
    · exact ⟨i,.inr ((he _ (hv i).2 _).mp hj')⟩
  · intro hu
    apply Finset.Subset.antisymm
    · intro b hb
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hb
      obtain ⟨i,rfl|rfl⟩ := mem_touched.mp hx
      · exact Serial.mem ⟨o,ho⟩ (hv i).1
      · exact Serial.mem ⟨o,ho⟩ (hv i).2
    · intro b hb
      obtain ⟨j,hj⟩ := o.surjective ⟨b,hb⟩
      have he' : (o j).val = b := congrArg Subtype.val hj
      obtain ⟨i,hi|hi⟩ := hu j.val j.isLt
      · exact Finset.mem_image.mpr ⟨(L.unfoldWord v i).1,mem_touched.mpr ⟨i,.inl rfl⟩,
          ((he _ (hv i).1 j).mpr hi).trans he'⟩
      · exact Finset.mem_image.mpr ⟨(L.unfoldWord v i).2,mem_touched.mpr ⟨i,.inr rfl⟩,
          ((he _ (hv i).2 j).mpr hi).trans he'⟩

end Lookup
end CoulombDynamics.Leaf
