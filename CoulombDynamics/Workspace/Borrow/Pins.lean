module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Workspace.Borrow.Layer

/-!
# Explicit offsets for the large loan

The array uses row-major order. The child workspace follows the array
and the loader's reusable scratch comes last. No enumeration of all
configurations, windows or seeds enters the addressing map.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Borrow

open Execution Matrix Function.Embedding CoulombDynamics.Partition
open scoped Classical Matrix.Norms.L2Operator
set_option synthInstance.maxSize 65536

def joinOrder {A B : Type} [Fintype A] [Fintype B]
    (a : A ≃ Fin (Fintype.card A)) (b : B ≃ Fin (Fintype.card B)) :
    A ⊕ B ≃ Fin (Fintype.card (A ⊕ B)) :=
  ((Equiv.sumCongr a b).trans finSumFinEquiv).trans (finCongr Fintype.card_sum.symm)

def rowOrder (S w m g : ℕ) :
    Window.Array S w m g ≃ Fin (Fintype.card (Window.Array S w m g)) :=
  ((Equiv.prodCongr (Equiv.refl (Fin S)) (Address.number (Window.Row w m g))).trans
    finProdFinEquiv).trans (finCongr (by rw [Fintype.card_prod,Fintype.card_fin]))

def recordOrder (m g : ℕ) : Fin (Fintype.card (RecordWires m g)) ≃ RecordWires m g :=
  ((finProdFinEquiv.sumCongr (Equiv.refl _)).trans finSumFinEquiv |>.trans
    (finCongr (card_recordWires m g).symm)).symm

theorem record_positive {m : ℕ} (g : ℕ) (hm : 1 ≤ m) : 0 < Fintype.card (RecordWires m g) := by
  rw [card_recordWires]
  have h := Nat.le_pow_clog (b:=2) (by decide) (2*m+1)
  by_cases ht : Nat.clog 2 (2*m+1) = 0
  · rw [ht,pow_zero] at h
    omega
  omega

variable {n S w m g Q P b K M h a t l : ℕ} {σ : Type} [Fintype σ]

def storeOrder (S w m g t l a : ℕ) :
    Loader.Store S w m g t l (Fin a) ≃ Fin (Fintype.card (Loader.Store S w m g t l (Fin a))) :=
  joinOrder (joinOrder (rowOrder S w m g) (finCongr (Fintype.card_fin a).symm))
    (Address.number _)

def pins (hsize : Fintype.card (Loader.Store S w m g t l (Fin a)) ≤ h) :
    Loader.Store S w m g t l (Fin a) ↪ Fin h :=
  (storeOrder S w m g t l a).toEmbedding.trans (Fin.castLEEmb hsize)

def donorBits (S w c t l a : ℕ) := (S*(13+17*w+2*c)+a) + Loader.scratch t l w

theorem donor_count (S w m g t l a : ℕ) :
    Fintype.card (Loader.Store S w m g t l (Fin a)) ≤
      donorBits S w (Fintype.card (RecordWires m g)) t l a := by
  simpa only [donorBits,card_recordWires,Fintype.card_fin] using
    Loader.store_count S w m g t l (Fin a)

end CoulombDynamics.Workspace.Borrow
