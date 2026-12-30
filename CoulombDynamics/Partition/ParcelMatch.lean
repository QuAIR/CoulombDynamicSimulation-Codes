module

public import CoulombDynamics.Partition.ParcelLink
public import CoulombDynamics.Partition.Transit

/-!
# The exact incoming and outgoing arrays for the payload exchange
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.Window.Split

open Execution ColorWord
open scoped Classical
set_option synthInstance.maxSize 2048

variable {n m g N Q P w S R W : ℕ} {J V σ : Type} [Fintype J] {ξ T : ℝ}
  {A : Layout N S J V} (F : Split A Q R) (D : System n m g N w σ V)

def home (x : A.States D) : Bits (Array S w m g) :=
  A.cells.write (fun j q => if F.run j then A.erase w m g j q else A.packet D j (x j) q)

def left (x : A.States D) (i : Fin S) := Function.curry (F.home D x) i ∘ parcel

theorem left_at (x : A.States D) (j : J) (q : Fin (A.len j)) :
    F.left D x (A.cells.atRow j q) = if F.run j then 0 else A.parcels D x (A.cells.atRow j q) := by
  funext a
  change F.home D x (A.cells.atRow j q,parcel a) = _
  rw [home,A.cells.write_row,A.parcels_at]
  split
  · exact congrFun (parcel_blank _ _ _ _) a
  rfl

theorem home_rest (x : A.States D) (i : Fin S) (a : Row w m g) (ha : a ∉ Set.range parcel) :
    F.home D x (i,a) = A.write D x (i,a) := by
  rcases A.cells.cases_row i with hg|⟨j,q,rfl⟩
  · rw [home,Layout.write,A.cells.write_gap _ hg,A.cells.write_gap _ hg]
  rw [home,A.cells.write_row,A.write_row]
  split
  · exact (A.packet_outside D x j q a ha).symm
  rfl

theorem home_eq (x y : A.States D) (h : F.hold D x = F.hold D y) :
    F.home D x = F.home D y := by
  funext ⟨i,a⟩
  rcases A.cells.cases_row i with hg|⟨j,q,rfl⟩
  · rw [home,home,A.cells.write_gap _ hg,A.cells.write_gap _ hg]
  rw [home,home,A.cells.write_row,A.cells.write_row]
  split
  · rfl
  rename_i hj
  rw [show x j = y j from congrFun h ⟨j,hj⟩]

theorem untouched (x : A.States D) {i : Fin S} (hi : i ∉ Set.range F.ship) :
    F.parcelCodes i = 0 ∧ F.left D x i = A.parcels D x i := by
  rcases A.cells.cases_row i with hg|⟨j,q,rfl⟩
  · refine ⟨A.cells.tabulate_gap _ _ hg,?_⟩
    rw [A.parcels_gap D x hg]
    exact funext fun a => A.cells.write_gap
      (fun j q => if F.run j then A.erase w m g j q else A.packet D j (x j) q) hg (parcel a)
  rw [parcelCodes,A.cells.tabulate_row,parcelCode,F.left_at]
  by_cases hr : F.run j
  · have hn : ¬q.val < (A.span j).count := fun hq => hi (F.ship_used j hr ⟨q.val,hq⟩)
    rw [ite_eq_left hr,dite_eq_right hn,ite_eq_left hr,A.parcels_empty D x j q hn]
    exact ⟨rfl,rfl⟩
  rw [ite_eq_right hr,ite_eq_right hr]
  exact ⟨rfl,rfl⟩

variable {D} (hQ : 4 ≤ Q) (hξ : 0 ≤ ξ) (ha : A.Valid D Q P W ξ T)

theorem parcel_match (x : A.States D) :
    Transit.Match Fin.val F.parcelCodes (A.parcels D x) (F.left D x)
      0 ((F.child hQ hξ ha).parcels D (F.restrict D x)) := by
  refine Transit.match_links F.ship (F.receive hQ hξ ha) Fin.val_injective ?_
    (fun _ hi => F.untouched D x hi) (F.receive_empty hQ hξ ha x)
  intro i
  refine ⟨F.parcelCodes_ship hQ hξ ha i,?_,F.parcels_link hQ hξ ha x i⟩
  change F.left D x (A.cells.atRow i.1.1.val (Fin.castLE (A.fits _) _)) = 0
  rw [F.left_at,ite_eq_left i.1.1.property]

end CoulombDynamics.Partition.Window.Split
