module

public import CoulombDynamics.Execution.Address

public import CoulombDynamics.Workspace.Borrow.Palette

/-!
# Individual color actions for actual binary seeds

The predicate checks the entire coloring. A load failure suppresses
every color, so the joint product becomes the identity on that sample.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Borrow

open Execution Matrix
open CoulombDynamics.Model (Config Op)
open CoulombDynamics.Frame (Label GeneratorTable)
open CoulombDynamics.Partition
open CoulombDynamics.Partition.ColorWord
open scoped Classical

variable {n m g Q q b B K P k : ℕ} {σ V : Type} [Fintype V] [DecidableEq V]
  [NeZero b] [NeZero B] {G : Table V (Config n m g)} {d T : ℝ}

def actualColors (D : Seed.BinaryField) (b Q P : ℕ) [NeZero b] (z : V → D.carrier)
    (a : D.SeedBits Q P) : V → ZMod b :=
  Seed.actual b D.index z (D.coefficients (2*Q*P) a)

def accepted (D : Seed.BinaryField) (b Q P : ℕ) [NeZero b] (z : V → D.carrier)
    (i : Fin K) (r : Tags (D.Coords Q P) K) : Prop :=
  Enabled i r ∧ ¬Load.rejected Q ((Fintype.card V : ℝ) / b) (actualColors D b Q P z r.1.1)

def oneColor (D : Seed.BinaryField) (Q P : ℕ) (z : V → D.carrier) (i : Fin K)
    (T : ℝ) (G : Table V (Config n m g)) (j : ZMod b) (r : Tags (D.Coords Q P) K) :
    Op n m g :=
  if accepted D b Q P z i r then path (child G (actualColors D b Q P z r.1.1) j) T else 1

omit [DecidableEq V] in
theorem oneColor_unitary (D : Seed.BinaryField) (Q P : ℕ) (z : V → D.carrier) (i : Fin K)
    (hg : Smooth G) (j : ZMod b) (r : Tags (D.Coords Q P) K) :
    oneColor D Q P z i T G j r ∈ Matrix.unitaryGroup _ ℂ := by
  rw [oneColor]
  split
  · exact (hg.child _ _).path_unitary _
  exact one_mem _

omit [DecidableEq V] in
theorem oneColor_product (D : Seed.BinaryField) (Q P B : ℕ) [NeZero B]
    (z : V → D.carrier) (i : Fin K) (hg : Smooth G) (hc : Separated G)
    (r : Tags (D.Coords Q P) K) :
    ((Address.entries _).map (fun j : ZMod (colorNode B 64 i.val) =>
      oneColor D Q P z i T G j r)).prod =
    switchAt i (D.samples Q P B 64 K z (Fintype.card V) T G i) r := by
  let b := colorNode B 64 i.val
  let c := actualColors D b Q P z r.1.1
  change ((Address.entries _).map (fun j : ZMod b => oneColor D Q P z i T G j r)).prod =
    if Enabled i r then Load.capped Q ((Fintype.card V : ℝ) / b) G T c else 1
  by_cases h : Enabled i r
  · rw [ite_eq_left h,Load.capped]
    split
    · rename_i hr
      have hd : ¬accepted D b Q P z i r := fun ha => ha.2 hr
      simp only [oneColor,ite_eq_right hd,List.prod_map_one]
    rename_i hr
    have ha : accepted D b Q P z i r := ⟨h,hr⟩
    rw [colorPath,show colored G c = _ from funext (colored_eq_sum G c)]
    simp only [oneColor,ite_eq_left ha]
    simpa only [Address.toFinset,path] using
      (ordered_sum_list (fun j => full (child G c j))
        (fun j => (hg.child c j).full_continuous) (fun j => (hg.child c j).full_skew)
        (hc.child_commute c) _ (Address.nodup _) T).symm
  have hd : ¬accepted D b Q P z i r := fun ha => h ha.1
  rw [ite_eq_right h]
  simp only [oneColor,ite_eq_right hd,List.prod_map_one]

namespace Packing

variable [Fintype σ] {p : Fin k × Bool ↪ Fin n}
  (L : Packing (Label n σ) V) {F : GeneratorTable n m g σ}

omit [NeZero b] in
theorem child_respects (hp : L.Together p) (h : Packable q T F)
    (c : V → ZMod b) (j : ZMod b) (t : ℝ) :
    Respects p (path (child (L.table F) c j) t) := by
  let w : Edge V → ℝ := fun e => if ∀ x ∈ e.val, c x = j then (b:ℝ)^(e.val.card-1) else 0
  have he : full (child (L.table F) c j) = fun s => ∑ e, w e • L.table F e s := by
    funext s
    rw [full_child]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    unfold w
    split <;> simp
  rw [path,he]
  exact hp.weighted h.exchange h.dense w _

theorem oneColor_respects (D : Seed.BinaryField) (Q P : ℕ) (z : V → D.carrier) (i : Fin K)
    (hp : L.Together p) (h : Packable q T F) (t : ℝ) (j : ZMod b) (r : Tags (D.Coords Q P) K) :
    Respects p (oneColor D Q P z i t (L.table F) j r) := by
  rw [oneColor]
  split
  · exact L.child_respects hp h _ _ _
  exact Respects.one _

end Packing
end CoulombDynamics.Workspace.Borrow
