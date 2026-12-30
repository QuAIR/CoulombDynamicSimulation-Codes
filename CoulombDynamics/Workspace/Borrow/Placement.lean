module

public import CoulombDynamics.Workspace.Borrow.TransferRows
public import CoulombDynamics.Workspace.Borrow.Loaded
public import CoulombDynamics.Workspace.Borrow.Suffix
public import CoulombDynamics.Workspace.Borrow.Packing

/-!
# Electronic addresses within a packed window

An occupied electron slot has a unique origin. Unoccupied slots, source
slots and the second position of a singleton have zero record fields.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Borrow

open Execution CoulombDynamics.Partition
open scoped Classical

variable {V σ : Type} {n W S w m g : ℕ}

abbrev Places (S : ℕ) := Fin S × Bool

namespace Packing

variable (P : Packing (Fin n ⊕ σ) V) (e : Fin W ↪ V) (hS : W ≤ S)

def place : Window.I P.label e ↪ Places S where
  toFun i := (Fin.castLE hS i.property.choose, P.side (.inl i.val))
  inj' := by
    intro i j he
    have hj : i.property.choose = j.property.choose :=
      Fin.ext (congrArg (fun k : Places S => k.1.val) he)
    have hv : P.label (.inl i.val) = P.label (.inl j.val) :=
      i.property.choose_spec.symm.trans ((congrArg e hj).trans j.property.choose_spec)
    exact Subtype.ext (Sum.inl.inj (P.unique _ _ hv (congrArg Prod.snd he)))

theorem place_iff (i : Window.I P.label e) (j : Fin W) (b : Bool) :
    P.place e hS i = (Fin.castLE hS j,b) ↔ P.decode (e j) b = some (.inl i.val) := by
  rw [P.decode_iff]
  constructor
  · intro h
    have hj : i.property.choose = j := Fin.ext (congrArg (fun k : Places S => k.1.val) h)
    exact ⟨i.property.choose_spec.symm.trans (congrArg e hj),congrArg Prod.snd h⟩
  rintro ⟨he,hb⟩
  have hj : i.property.choose = j := e.injective (i.property.choose_spec.trans he)
  simp [place,hj,hb]

def fields (a : Bits (Window.Array S w m g)) (j : Places S) : Bits (RecordWires m g) :=
  fun t => a (j.1,.inr (j.2,.inr t))

variable (index : V → ℕ) (src : σ → Bits (Window.Position w))
  (on : Bit) {slots : ℕ} (hs : W ≤ slots) (hu : slots ≤ S)
  (den : ℕ) (x : Window.State P.label e m g)

include hs hu in
theorem fields_at (i : Window.I P.label e) :
    fields (Window.store P.label P.decode e index src S on slots den x) (P.place e (hs.trans hu) i)
      = recordCode m g (x i) := by
  obtain ⟨j,hj⟩ := i.property
  let b := P.side (.inl i.val)
  have hd : P.decode (e j) b = some (.inl i.val) := (P.decode_iff _ _ _).mpr ⟨hj.symm,rfl⟩
  rw [(P.place_iff _ _ _ _ _).mpr hd]
  exact funext (Window.read_electron P.label P.decode e index src S on hs hu den x i j b hd)

include hs hu in
theorem fields_off (j : Places S) (hj : j ∉ Set.range (P.place e (hs.trans hu))) :
    fields (Window.store P.label P.decode e index src S on slots den x) j = 0 := by
  obtain ⟨j,b⟩ := j
  by_cases h : j.val < W
  · let k : Fin W := ⟨j.val,h⟩
    funext t
    change Window.row P.label P.decode e index src on slots den x k.val (.inr (b,.inr t)) = 0
    rw [Window.row_occupied _ _ _ _ _ _ hs]
    change Window.payload P.label e x (P.decode (e k) b) t = 0
    cases he : P.decode (e k) b with
    | none => rfl
    | some v =>
      cases v with
      | inr => rfl
      | inl i =>
        have hi : P.label (.inl i) ∈ Set.range e := ⟨k,((P.decode_iff _ _ _).mp he).1.symm⟩
        exact False.elim (hj ⟨⟨i,hi⟩,(P.place_iff e _ ⟨i,hi⟩ k b).mpr he⟩)
  funext t
  by_cases he : j.val < slots <;> simp [fields, Window.store, Window.row, he, h]

end Packing

abbrev Candidates (n S : ℕ) := Places S ⊕ (Fin S × Fin (n%2))

def placement (n S : ℕ) : Patch (Candidates n S) (FrontRows n S) (Places S) where
  src
    | .inl x => .inl x
    | .inr x => .inr x.2
  dst
    | .inl x => x
    | .inr x => (x.1,false)
  unique := by rintro (⟨i,j⟩|⟨i,j⟩) (⟨a,b⟩|⟨a,b⟩) h k <;> simp_all

theorem candidates_bound (n S : ℕ) : Fintype.card (Candidates n S) ≤ 3*S := by
  simp [Candidates, Places]
  have h : S * (n%2) ≤ S := by simpa using Nat.mul_le_mul_left S (show n%2 ≤ 1 by omega)
  omega

end CoulombDynamics.Workspace.Borrow
