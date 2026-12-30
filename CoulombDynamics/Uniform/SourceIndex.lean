module

public import CoulombDynamics.Execution.Address

public import CoulombDynamics.Uniform.Physical

/-!
# Streaming order of the split source list
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Uniform

open Model CoulombDynamics.Frame

variable {s : ℕ} (d : Fin s → ℕ)

/-- Number of rows before block j. -/
def offset (j : ℕ) := ∑ i : Fin s, if i.val < j then d i else 0

@[simp] theorem offset_zero : offset d 0 = 0 := by simp [offset]

@[simp] theorem offset_end : offset d s = ∑ i, d i := by
  simp [offset]

theorem offset_mono : Monotone (offset d) := by
  intro j k h
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : i.val < j
  · simp [hi,hi.trans_le h]
  simp [hi]

theorem offset_next (i : Fin s) : offset d (i.val+1) = offset d i.val + d i := by
  have he (j : Fin s) : (if j.val < i.val+1 then d j else 0) =
      (if j.val < i.val then d j else 0) + (if j = i then d i else 0) := by
    by_cases h : j = i
    · simp [h]
    rw [ite_eq_right h,add_zero]
    congr 1
    exact propext (by omega)
  simp only [offset,he,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

def ordinal (x : Σ i : Fin s, Fin (d i)) := offset d x.1.val + x.2.val

theorem ordinal_below (x : Σ i : Fin s, Fin (d i)) :
    ordinal d x < offset d (x.1.val+1) := by
  rw [offset_next]
  exact Nat.add_lt_add_left x.2.isLt _

theorem ordinal_injective : Function.Injective (ordinal d) := by
  rintro ⟨i,k⟩ ⟨j,l⟩ h
  have he : i = j := by
    rcases lt_trichotomy i j with h'|h'|h'
    · have ht := (ordinal_below d ⟨i,k⟩).trans_le (offset_mono d (show i.val+1 ≤ j.val from h'))
      exact False.elim ((ht.trans_le (Nat.le_add_right _ l.val)).ne h)
    · exact h'
    have ht := (ordinal_below d ⟨j,l⟩).trans_le (offset_mono d (show j.val+1 ≤ i.val from h'))
    exact False.elim ((ht.trans_le (Nat.le_add_right _ k.val)).ne h.symm)
  subst j
  have hk : k = l := Fin.ext (Nat.add_left_cancel h)
  rw [hk]

/-- Resolve one row using a prefix column. Each comparison chooses the next
bit, most significant first. The forward ordinal and this inverse agree
even when adjacent offsets coincide. -/
def seekRow (column : ℕ → ℕ) (x : ℕ) : ℕ → ℕ → ℕ
  | 0, a => a
  | k+1, a =>
    let j := a+2^k
    seekRow column x k (if column j ≤ x then j else a)

theorem seekRow_bounds {a x k : ℕ}
    (ha : offset d a ≤ x) (hb : x < offset d (a+2^k)) :
    let i := seekRow (offset d) x k a
    offset d i ≤ x ∧ x < offset d (i+1) := by
  induction k generalizing a with
  | zero => exact ⟨ha,by simpa [seekRow] using hb⟩
  | succ k ih =>
    rw [seekRow]
    dsimp only
    split
    · rename_i h
      exact ih h (by rwa [Nat.add_assoc,← Nat.mul_two,← pow_succ])
    · exact ih ha (Nat.lt_of_not_ge (by assumption))

def rowIndex (x : Fin (∑ i, d i)) : ℕ :=
  seekRow (offset d) x.val (Nat.clog 2 s) 0

theorem rowIndex_bounds (x : Fin (∑ i, d i)) :
    offset d (rowIndex d x) ≤ x.val ∧ x.val < offset d (rowIndex d x + 1) := by
  have hs : s ≤ 2^Nat.clog 2 s := Nat.le_pow_clog (by decide) _
  apply seekRow_bounds d
  · simp
  · rw [zero_add]
    exact x.isLt.trans_le ((offset_end d).symm.trans_le (offset_mono d hs))

theorem rowIndex_lt (x : Fin (∑ i, d i)) : rowIndex d x < s := by
  by_contra! h
  exact (Nat.not_le.mpr x.isLt) ((offset_end d).symm.trans_le
    ((offset_mono d h).trans (rowIndex_bounds d x).1))

def rowAt (x : Fin (∑ i, d i)) : Σ i : Fin s, Fin (d i) :=
  let i : Fin s := ⟨rowIndex d x,rowIndex_lt d x⟩
  ⟨i,⟨x.val-offset d i.val,by
    have h : x.val < offset d (i.val+1) := (rowIndex_bounds d x).2
    have h' : offset d i.val ≤ x.val := (rowIndex_bounds d x).1
    rw [offset_next] at h
    omega⟩⟩

theorem ordinal_rowAt (x : Fin (∑ i, d i)) : ordinal d (rowAt d x) = x.val :=
  Nat.add_sub_of_le (rowIndex_bounds d x).1

def rowOrder : (Σ i : Fin s, Fin (d i)) ≃ Fin (∑ i, d i) where
  toFun x := ⟨ordinal d x, (ordinal_below d x).trans_le
    ((offset_mono d x.1.isLt).trans_eq (offset_end d))⟩
  invFun := rowAt d
  left_inv _ := ordinal_injective d (ordinal_rowAt d _)
  right_inv x := Fin.ext (ordinal_rowAt d x)

instance : Execution.Address (Σ i : Fin s, Fin (d i)) := ⟨_,rowOrder d⟩

variable {p : Parameters} {T : ℝ} {b : ℕ} (r : ScalarSample p T b)

/-- The first row is a zero-weight dummy. Copies of each actual source
are consecutive, in input order, even for nonintegral positive weights. -/
def replicaOrder : r.Replica ≃ Fin (Fintype.card r.Replica) :=
  ((Equiv.optionCongr (rowOrder r.coarse.copies)).trans (finSuccEquiv _).symm).trans
    (finCongr (by simp [ScalarSample.Replica, CoarseCharges.Replica]))

theorem number_replica : Execution.Address.number r.Replica = replicaOrder r := rfl

theorem replicaOrder_dummy : (replicaOrder r none).val = 0 := rfl

theorem replicaOrder_some (i : Fin p.sources) (k : Fin (r.coarse.copies i)) :
    (replicaOrder r (some ⟨i,k⟩)).val = offset r.coarse.copies i.val + k.val + 1 := rfl

def labelOrder (n : ℕ) : Label n r.Replica ≃ Fin (r.records n) :=
  ((Equiv.sumCongr (Equiv.refl _) (replicaOrder r)).trans finSumFinEquiv).trans
    (finCongr (recordCount_eq n r.Replica).symm)

theorem labelOrder_electron {n : ℕ} (i : Fin n) :
    (labelOrder r n (.inl i)).val = i.val := rfl

theorem labelOrder_source (n : ℕ) (i : r.Replica) :
    (labelOrder r n (.inr i)).val = n + (replicaOrder r i).val := rfl

end CoulombDynamics.Uniform
