module

public import CoulombDynamics.Partition.LocalTable
public import CoulombDynamics.Partition.Groups
public import CoulombDynamics.Partition.ColorTheorem

/-!
# Following the same records through successive restrictions

Only the product of the palette sizes and the embedding of the surviving
records enter the generator. In particular, enumeration in current slot
order gives the finite support sum consumed by the leaf circuit.
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.ColorWord

open Finset
open scoped Matrix.Norms.L2Operator Classical

variable {V U J ι : Type*} {N b Q P : ℕ} {ξ T : ℝ}

def mapEdge (e : U ↪ V) (s : Edge U) : Edge V := ⟨s.val.map e, s.property.map⟩

def roster (e : U ↪ V) (f : ℕ) (G : Table V ι) : Table U ι :=
  fun s t => (f : ℝ) ^ (s.val.card - 1) • G (mapEdge e s) t

theorem roster_root (G : Table V ι) : roster (Function.Embedding.refl V) 1 G = G := by
  funext s t
  have hm : mapEdge (Function.Embedding.refl V) s = s := Subtype.ext Finset.map_refl
  simp [roster, hm]

theorem mapEdge_trans (e : U ↪ V) (d : J ↪ U) (s : Edge J) :
    mapEdge e (mapEdge d s) = mapEdge (d.trans e) s :=
  Subtype.ext (Finset.map_map _ _ _)

theorem roster_trans (e : U ↪ V) (d : J ↪ U) (f k : ℕ) (G : Table V ι) :
    roster d k (roster e f G) = roster (d.trans e) (f * k) G := by
  funext s t
  have hc : (mapEdge d s).val.card = s.val.card := Finset.card_map _
  simp only [roster, hc, mapEdge_trans, smul_smul, Nat.cast_mul, mul_pow]
  rw [mul_comm]

theorem child_roster (e : U ↪ V) (f : ℕ) (G : Table V ι)
    (c : U → ZMod b) (j : ZMod b) :
    child (roster e f G) c j =
      roster ((Function.Embedding.subtype (fun u => c u = j)).trans e) (f * b) G :=
  roster_trans _ _ _ _ _

theorem full_roster [Fintype U] {B : Finset V → ℝ → Matrix ι ι ℂ}
    (h : ∀ t, B ∅ t = 0) (e : U ↪ V) (f : ℕ) (t : ℝ) :
    full (roster e f (nonemptyTable B)) t =
      ∑ s : Finset U, (f : ℝ) ^ (s.card - 1) • B (s.map e) t := by
  exact full_nonempty (fun s t => (f : ℝ) ^ (s.card - 1) • B (s.map e) t)
    (fun s => by simp [h]) t

theorem full_roster_equiv [Fintype U] [Fintype J] {B : Finset V → ℝ → Matrix ι ι ℂ}
    (h : ∀ t, B ∅ t = 0) (e : U ↪ V) (r : J ≃ U) (f : ℕ) (t : ℝ) :
    full (roster e f (nonemptyTable B)) t =
      ∑ s : Finset J, (f : ℝ) ^ (s.card - 1) • B (s.map (r.toEmbedding.trans e)) t := by
  rw [full_roster h]
  symm
  exact Fintype.sum_equiv r.finsetCongr _ _ fun s => by
    rw [Equiv.finsetCongr_apply, Finset.card_map, Finset.map_map]

theorem full_roster_fin [Fintype U] {B : Finset V → ℝ → Matrix ι ι ℂ}
    (h : ∀ t, B ∅ t = 0) (e : U ↪ V) (f : ℕ) (t : ℝ) :
    full (roster e f (nonemptyTable B)) t =
      ∑ s : Finset (Fin (Fintype.card U)), (f : ℝ) ^ (s.card - 1) •
        B (s.map ((Fintype.equivFin U).symm.toEmbedding.trans e)) t :=
  full_roster_equiv h e _ f t

theorem path_roster_fin [Fintype U] [Fintype ι] [DecidableEq ι]
    {B : Finset V → ℝ → Matrix ι ι ℂ}
    (h : ∀ t, B ∅ t = 0) (e : U ↪ V) (f : ℕ) (t : ℝ) :
    path (roster e f (nonemptyTable B)) t =
      Frame.ordered (fun u => ∑ s : Finset (Fin (Fintype.card U)), (f : ℝ) ^ (s.card - 1) •
        B (s.map ((Fintype.equivFin U).symm.toEmbedding.trans e)) u) t := by
  rw [path, funext (full_roster_fin h e f)]

theorem den_times_records (g : GroupSpec N) (h : g.Valid Q P ξ T) :
    g.den * Fintype.card g.sites ≤ 2 * N :=
  (Nat.mul_le_mul_left _ (g.record_count h)).trans (Nat.mul_div_le _ _)

end CoulombDynamics.Partition.ColorWord
