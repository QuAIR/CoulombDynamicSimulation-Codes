module

public import CoulombDynamics.Workspace.Borrow.Records
public import CoulombDynamics.Frame.Split

/-!
# Pairs as packed labels

Each original label has one of two positions in its packed record. An
individual packed label selected by a support has exactly three possible
nonempty subsets of positions before invalid padding is rejected.
-/

@[expose] public section
noncomputable section

namespace CoulombDynamics.Workspace.Borrow

open Finset
open CoulombDynamics.Frame (Label)

variable {V B : Type*} {n : ℕ} {σ : Type*}

/-- A grouping into singletons and pairs, including every original label. -/
structure Packing (V B : Type*) where
  label : V → B
  side : V → Bool
  onto : Function.Surjective label
  unique : ∀ x y, label x = label y → side x = side y → x = y

namespace Packing

variable (P : Packing V B)

include P in
theorem count [Fintype V] [Fintype B] : Fintype.card B ≤ Fintype.card V :=
  Fintype.card_le_of_surjective _ P.onto

include P in
theorem double [Fintype V] [Fintype B] : Fintype.card V ≤ 2 * Fintype.card B := by
  let e : V → Bool × B := fun x => (P.side x,P.label x)
  have hi : Function.Injective e := fun x y h =>
    P.unique x y (congrArg Prod.snd h) (congrArg Prod.fst h)
  simpa using Fintype.card_le_of_injective e hi

/-- Decode either position, returning none at padding. -/
def decode (b : B) (s : Bool) : Option V := by
  classical
  exact if h : ∃ x, P.label x = b ∧ P.side x = s then some h.choose else none

theorem decode_iff (b : B) (s : Bool) (x : V) :
    P.decode b s = some x ↔ P.label x = b ∧ P.side x = s := by
  classical
  unfold decode
  split
  · rename_i h
    rw [Option.some.injEq]
    exact ⟨fun he => he ▸ h.choose_spec, fun hx =>
      P.unique _ _ (h.choose_spec.1.trans hx.1.symm) (h.choose_spec.2.trans hx.2.symm)⟩
  rename_i hn
  exact ⟨fun h => (by cases h),fun h => False.elim (hn ⟨x,h⟩)⟩

variable [Fintype V] [DecidableEq B]

def fiber (s : Finset B) : Finset (Finset V) := univ.filter fun e => e.image P.label = s

@[simp] theorem mem_fiber {s : Finset B} {e : Finset V} :
    e ∈ P.fiber s ↔ e.image P.label = s := by simp [fiber]

theorem fiber_card_le {s : Finset B} {e : Finset V} (h : e ∈ P.fiber s) :
    s.card ≤ e.card := by rw [← (P.mem_fiber.mp h)]; exact card_image_le

/-- Three padding choices per selected label. -/
abbrev Trit := {S : Finset Bool // S.Nonempty}

theorem trit_card : Fintype.card Trit = 3 := by decide

def choices (s : Finset B) (e : ↥(P.fiber s)) (b : ↥s) : Trit :=
  ⟨(e.val.filter fun x => P.label x = b.val).image P.side, by
    have hb := (Finset.ext_iff.mp (P.mem_fiber.mp e.property) b.val).mpr b.property
    obtain ⟨x,hx,he⟩ := mem_image.mp hb
    exact ⟨_,mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,he⟩,rfl⟩⟩⟩

theorem side_choice (s : Finset B) (e : ↥(P.fiber s)) (x : V) (hx : P.label x ∈ s) :
    P.side x ∈ (P.choices s e ⟨_,hx⟩).val ↔ x ∈ e.val := by
  change P.side x ∈ (e.val.filter fun a => P.label a = P.label x).image P.side ↔ _
  rw [mem_image]
  constructor
  · rintro ⟨a,ha,he⟩
    obtain ⟨hm,hl⟩ := mem_filter.mp ha
    exact P.unique _ _ hl he ▸ hm
  exact fun hm => ⟨x,mem_filter.mpr ⟨hm,rfl⟩,rfl⟩

theorem choices_injective (s : Finset B) : Function.Injective (P.choices s) := by
  intro e f he
  apply Subtype.ext
  ext x
  by_cases hx : P.label x ∈ s
  · rw [← P.side_choice s e x hx, ← P.side_choice s f x hx, he]
  have hn (a : ↥(P.fiber s)) : x ∉ a.val := fun h => hx (by
    rw [← P.mem_fiber.mp a.property]; exact mem_image_of_mem _ h)
  simp [hn]

theorem fiber_bound (s : Finset B) : (P.fiber s).card ≤ 3^s.card := by
  have h := Fintype.card_le_of_injective _ (P.choices_injective s)
  rwa [Fintype.card_coe, Fintype.card_fun, trit_card, Fintype.card_coe] at h

end Packing

/-- Consecutive electrons are paired. An odd final record and all classical
sources retain their own labels. -/
def consecutive (n : ℕ) (σ : Type*) : Packing (Label n σ) (Label ((n+1)/2) σ) where
  label
    | .inl i => .inl ⟨i.val / 2, by omega⟩
    | .inr a => .inr a
  side
    | .inl i => decide (i.val % 2 = 1)
    | .inr _ => false
  onto := by
    rintro (i|a)
    · refine ⟨.inl ⟨2*i.val,by omega⟩,?_⟩
      simp
    exact ⟨.inr a,rfl⟩
  unique := by
    rintro (i|a) (j|b) he hs <;> simp at he hs ⊢
    · omega
    exact he

theorem consecutive_pair {base k : ℕ} (h : base + 2*k ≤ n) (hb : base % 2 = 0)
    (i : Fin k) :
    (consecutive n σ).label (.inl (pairs base h (i,false))) =
      (consecutive n σ).label (.inl (pairs base h (i,true))) := by
  simp [consecutive,pairs]
  omega

end CoulombDynamics.Workspace.Borrow
