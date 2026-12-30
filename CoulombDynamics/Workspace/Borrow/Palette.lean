module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Workspace.Borrow.Series
public import CoulombDynamics.Partition.LocalTable

/-!
# Fixed serial order over interpolation labels and colors

Each interpolation label has its own color count. All labels use the
same physical program list. On every basis value of the immutable
control register only the selected interpolation branch can act.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Borrow

open Execution Matrix
open CoulombDynamics.Model (Config Op)
open CoulombDynamics.Partition
open CoulombDynamics.Partition.ColorWord
open scoped Classical

variable {S W : Type} {n m g K k L : ℕ} {b : Fin K → ℕ}

def Enabled (i : Fin K) (z : Tags S K) := z.2 = 0 ∧ z.1.2 = .inl i

def switchAt (i : Fin K) (U : Bits S → Op n m g) (z : Tags S K) : Op n m g :=
  if Enabled i z then U z.1.1 else 1

theorem switch_prod (U : Fin K → Bits S → Op n m g) (z : Tags S K) :
    ((Address.entries _).map fun i => switchAt i (U i) z).prod = taggedChoice U z := by
  by_cases hz : z.2 = 0
  · cases hj : z.1.2 with
    | inl j =>
      rw [List.prod_map_eq_pow_single j]
      · have h : (Address.entries _).count j = 1 :=
          (List.nodup_iff_count_le_one.mp (Address.nodup _) j).antisymm
            (List.count_pos_iff.mpr (by simp))
        simp [switchAt,Enabled,h,hz,hj,taggedChoice]
      intro i hi _
      simp [switchAt,Enabled,hj,Ne.symm hi]
    | inr u => simp [switchAt,Enabled,hj,taggedChoice,hz]
  simp [switchAt,Enabled,hz,taggedChoice]

def paletteCode [∀ i, NeZero (b i)] (f : (i : Fin K) → ZMod (b i) → Program W) : Program W :=
  series (fun i => series (f i) (Address.entries _)) (Address.entries _)

theorem palette_length [∀ i, NeZero (b i)] {M : ℕ}
    (f : (i : Fin K) → ZMod (b i) → Program W)
    (hb : ∀ i, b i ≤ M) (hl : ∀ i j, (f i j).length ≤ L) :
    (paletteCode f).length ≤ K*(M*L) := by
  have hh (i : Fin K) : (series (f i) (Address.entries _)).length ≤ M*L := by
    refine (series_length _ (hl i) _).trans ?_
    simpa only [Address.length,ZMod.card] using
      Nat.mul_le_mul_right L (hb i)
  simpa only [paletteCode,Address.length,Fintype.card_fin] using
    series_length _ hh (Address.entries _)

variable [Fintype W] [DecidableEq W] [Fintype S] [DecidableEq S]
  {p : Fin k × Bool ↪ Fin n} {e : Config n m g × Tags S K ↪ Bits W}

theorem palette_clean [∀ i, NeZero (b i)] {M : ℕ} {η : ℝ}
    (f : (i : Fin K) → ZMod (b i) → Program W)
    (G : (i : Fin K) → ZMod (b i) → Tags S K → Op n m g)
    (U : Fin K → Bits S → Op n m g)
    (hb : ∀ i, b i ≤ M) (hη : 0 ≤ η)
    (hf : ∀ i j, Reusable e p (f i j) (G i j) η)
    (hg : ∀ i z, ((Address.entries _).map (fun j => G i j z)).prod = switchAt i (U i) z) :
    Clean e (SeedPaired p) (paletteCode f) (blockDiagonal (taggedChoice U))
      (K * ((M : ℝ)*η)) := by
  have hh (i : Fin K) :
      Reusable e p (series (f i) (Address.entries _)) (switchAt i (U i)) (M*η) := by
    have h := Reusable.run (hf i) (Address.entries _)
    simp only [hg,Address.length,ZMod.card] at h
    exact ⟨h.unitary,h.respects,h.clean.weaken
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hb i)) hη)⟩
  have h := (Reusable.run hh (Address.entries _)).clean
  simp only [switch_prod,Address.length,Fintype.card_fin] at h
  exact h

end CoulombDynamics.Workspace.Borrow
