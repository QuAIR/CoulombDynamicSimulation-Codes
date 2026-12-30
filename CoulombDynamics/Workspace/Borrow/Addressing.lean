module

public import CoulombDynamics.Workspace.Borrow.Lookup
public import CoulombDynamics.Workspace.Borrow.Guidance

/-!
# Explicit row access for the packed catalog

Only the even/odd coordinates of an electron pair and a read-only
source lookup are needed to compute the static row at a given address.
No search over admissible quantum configurations is involved.
-/

@[expose] public section

namespace CoulombDynamics.Workspace.Borrow.Lookup

open Execution CoulombDynamics.Partition
open CoulombDynamics.Frame (Label)

variable {n w : ℕ} {σ : Type}

/-- Direct decoding, including the odd last electron and the empty side of a source. -/
def decode (n : ℕ) : Packed n σ → Bool → Option (Label n σ)
  | .inl i,b =>
    if h : 2*i.val + b.toNat < n then some (.inl ⟨_,h⟩) else none
  | .inr a,b => if b then none else some (.inr a)

theorem decode_eq (v : Packed n σ) (b : Bool) : (consecutive n σ).decode v b = decode n v b := by
  apply Option.ext
  rintro (i|a)
  rw [(consecutive n σ).decode_iff]
  · cases v <;> cases b <;> simp [consecutive,decode,Fin.ext_iff] <;> omega
  rw [(consecutive n σ).decode_iff]
  cases v <;> cases b <;> simp [consecutive,decode,eq_comm]

variable [Fintype σ] (ord : σ ≃ Fin (Fintype.card σ))

theorem pair_key (i : Fin ((n+1)/2)) : ((catalog n ord).key (.inl i)).val = i.val := rfl

theorem source_key (n : ℕ) (a : σ) :
    ((catalog n ord).key (.inr a)).val = (n+1)/2 + (ord a).val := rfl

def fetch (n : ℕ) (read : Fin (Fintype.card σ) → σ)
    (i : Fin (Fintype.card (Packed n σ))) : Packed n σ :=
  if h : i.val < (n+1)/2 then .inl ⟨i.val,h⟩
  else .inr (read ⟨i.val-(n+1)/2,by
    have hi := i.isLt
    simp [Packed,Frame.Label] at hi
    omega⟩)

theorem fetch_eq (read : Fin (Fintype.card σ) → σ) (hr : ∀ j, ord (read j) = j)
    (i : Fin (Fintype.card (Packed n σ))) : (catalog n ord).key.symm i = fetch n read i := by
  apply (catalog n ord).key.injective
  rw [Equiv.apply_symm_apply]
  apply Fin.ext
  unfold fetch
  split
  · rfl
  rw [source_key,hr]
  simp
  omega

def row (n : ℕ) (read : Fin (Fintype.card σ) → σ) (src : σ → Bits (Window.Position w))
    (a : ℕ) : Bits (Info w) :=
  if hi : a < Fintype.card (Packed n σ) then
    Sum.elim (Sum.elim 0 (Sum.elim 0 (Sum.elim 1
      (fun i => if i.1 = 4 then digits w a i.2 else 0))))
      fun i => Window.metadata src (decode n (fetch n read ⟨_,hi⟩) i.1) i.2
  else 0

theorem original_eq (n : ℕ) (read : Fin (Fintype.card σ) → σ) (hr : ∀ j, ord (read j) = j)
    (src : σ → Bits (Window.Position w)) (a : ℕ) :
    original (consecutive n σ) src (catalog n ord) a = row n read src a := by
  simp only [original,row,staticInfo,fetch_eq ord read hr,decode_eq]

end CoulombDynamics.Workspace.Borrow.Lookup
