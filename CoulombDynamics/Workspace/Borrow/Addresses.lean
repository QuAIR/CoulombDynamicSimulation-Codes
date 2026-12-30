module

public import CoulombDynamics.Workspace.Borrow.Stream

/-!
# Static address order for a stream of equally sized blocks
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Borrow

open Execution

variable {V X I : Type} {N n m w : ℕ} [Fintype X] [DecidableEq X]

theorem range_vals (n : ℕ) : (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem <;> simp

def picked (s : ℕ → Routing.Guard X m) (x : Bits X) (N : ℕ) : List ℕ :=
  (List.range N).filter fun i => (s i).bit x == 1

def blockAt (s : ℕ → Routing.Guard X m) (n a : ℕ) : Block n X m ℕ where
  test i := s (a+i.val)
  item i := a+i.val

def chunks (s : ℕ → Routing.Guard X m) (n : ℕ) : ℕ → List (Block n X m ℕ)
  | 0 => []
  | k+1 => chunks s n k ++ [blockAt s n (k*n)]

@[simp] theorem chunks_length (s : ℕ → Routing.Guard X m) (n k : ℕ) :
    (chunks s n k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [chunks,ih]

theorem chunks_collect (s : ℕ → Routing.Guard X m) (x : Bits X) (n k : ℕ) :
    Block.collect x (chunks s n k) = picked s x (k*n) := by
  induction k with
  | zero => simp [chunks,picked,Block.collect]
  | succ k ih =>
    rw [chunks,Nat.succ_mul,Block.collect,List.flatMap_append]
    unfold Block.collect at ih
    rw [ih,picked,picked,List.range_add,List.filter_append]
    congr 1
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
    rw [← range_vals n,List.map_map,List.filter_map]
    rfl

structure Directory (V : Type) (N : ℕ) where
  key : V ≃ Fin N

namespace Directory

variable (a : Directory V N) (s : V → Routing.Guard X m)

def extended (hm : 1 ≤ m) (i : ℕ) : Routing.Guard X m :=
  if h : i < N then s (a.key.symm ⟨i,h⟩)
  else ⟨Network.fixed X 0,by simpa using hm⟩

def scan (hm : 1 ≤ m) (n k : ℕ) := chunks (a.extended s hm) n k

def addresses (x : Bits X) : List ℕ :=
  ((selected (s ∘ a.key.symm) x).map Fin.val)

theorem sorted_addresses (x : Bits X) : (a.addresses s x).Pairwise (· < ·) :=
  (selected_sorted _ _).map _ (fun _ _ h => h)

theorem address_iff (x : Bits X) (i : ℕ) :
    i ∈ a.addresses s x ↔ ∃ v, (s v).bit x = 1 ∧ (a.key v).val = i := by
  rw [addresses,List.mem_map]
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact ⟨a.key.symm i,(mem_selected _ _ _).mp hi,by simp⟩
  rintro ⟨v,hv,rfl⟩
  exact ⟨a.key v,by simp [hv],rfl⟩

theorem below (x : Bits X) {i : ℕ} (hi : i ∈ a.addresses s x) : i < N := by
  obtain ⟨v,_,rfl⟩ := (a.address_iff s x i).mp hi
  exact (a.key v).isLt

theorem scan_collect (hm : 1 ≤ m) (x : Bits X) {k n : ℕ} (hn : N ≤ k*n) :
    Block.collect x (a.scan s hm n k) = a.addresses s x := by
  rw [scan,chunks_collect]
  refine ((List.sortedLT_range _).pairwise.filter _).eq_of_mem_iff (a.sorted_addresses s x) ?_
  intro i
  rw [List.mem_filter,List.mem_range,beq_iff_eq,a.address_iff]
  constructor
  · rintro ⟨_,hi⟩
    by_cases h : i < N
    · rw [extended,dite_eq_left h] at hi
      exact ⟨a.key.symm ⟨i,h⟩,hi,by simp⟩
    simp [extended,h,Routing.Guard.bit] at hi
  rintro ⟨v,hv,rfl⟩
  exact ⟨(a.key v).isLt.trans_le hn,by simp [extended,hv]⟩

def entry (x : Bits X) : Fin (a.addresses s x).length ↪ V where
  toFun i := a.key.symm ⟨_,a.below s x ((a.addresses s x).get_mem i)⟩
  inj' := by
    intro i j h
    have hg := congrArg Fin.val (a.key.symm.injective h)
    exact ((a.sorted_addresses s x).nodup.get_inj_iff).mp hg

theorem entry_key (x : Bits X) (i : Fin (a.addresses s x).length) :
    (a.key (a.entry s x i)).val = (a.addresses s x).get i := by
  simp [entry]

theorem entry_range (x : Bits X) (v : V) :
    v ∈ Set.range (a.entry s x) ↔ (s v).bit x = 1 := by
  constructor
  · rintro ⟨i,rfl⟩
    obtain ⟨v,hv,hk⟩ := (a.address_iff s x _).mp ((a.addresses s x).get_mem i)
    have he : a.entry s x i = v := a.key.injective (Fin.ext ((a.entry_key s x i).trans hk.symm))
    rwa [he]
  intro hv
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp ((a.address_iff s x _).mpr ⟨v,hv,rfl⟩)
  exact ⟨i,a.key.injective (Fin.ext ((a.entry_key s x i).trans hi))⟩

theorem count [Fintype V] (x : Bits X) :
    (a.addresses s x).length = Routing.loadOf s x := by
  rw [addresses,List.length_map,selected_length]
  exact Fintype.sum_equiv a.key.symm _ _ (fun _ => rfl)

end Directory
end CoulombDynamics.Workspace.Borrow
