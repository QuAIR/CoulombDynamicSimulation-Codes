module

public import CoulombDynamics.Workspace.Borrow.Threshold
public import CoulombDynamics.Uniform.SourceIndex

/-!
# Logarithmic lookups for packed color tests and split sources

The rejection cap and the inverse of the source order can each be
computed with one comparison per bit. For the second lookup the input
is the read-only table of prefix offsets, including the final sentinel.
The proof allows zero-length blocks and repeated offsets.
-/

@[expose] public section
namespace CoulombDynamics.Workspace.Borrow.Lookup

open Model CoulombDynamics.Uniform CoulombDynamics.Frame

/-- Set the next most significant bit exactly when the predicate holds. -/
def search (test : ℕ → Bool) : ℕ → ℕ → ℕ
  | 0, a => a
  | w+1, a =>
    let j := a+2^w
    search test w (if test j then j else a)

theorem search_eq {test : ℕ → Bool} {w a y : ℕ} (lo : a ≤ y) (hi : y < a+2^w)
    (ht : ∀ j, test j = true ↔ j ≤ y) : search test w a = y := by
  induction w generalizing a with
  | zero => simp only [search,pow_zero] at *; omega
  | succ w ih =>
    rw [pow_succ] at hi
    rw [search]
    simp only [ht]
    split <;> exact ih (by omega) (by omega)

def allowed (Q N b j : ℕ) : Bool :=
  decide (j ≤ N ∧ ¬(N < j*b ∧ 64*Q*N*b < (j*b-N)^2))

theorem cap {w Q N b : ℕ} [NeZero b] (h : N < 2^w) :
    search (allowed Q N b) w 0 = threshold Q N b := by
  refine search_eq (Nat.zero_le _) (by simpa using (threshold_le Q N b).trans_lt h) ?_
  intro j
  rw [allowed,decide_eq_true_eq]
  exact ⟨fun t => (threshold_iff t.1).mpr t.2,
    fun t => ⟨t.trans (threshold_le Q N b),(threshold_iff (t.trans (threshold_le Q N b))).mp t⟩⟩

/-- At most one in-range offset lookup per search step. -/
def preceding (s : ℕ) (table : ℕ → ℕ) (x j : ℕ) : Bool :=
  if j ≤ s then decide (table j ≤ x) else false

variable {s : ℕ} (d : Fin s → ℕ)

theorem block {w : ℕ} (h : s ≤ 2^w) (i : Fin s) (k : Fin (d i)) :
    search (preceding s (Uniform.offset d) (Uniform.offset d i.val+k.val)) w 0 = i.val := by
  refine search_eq (Nat.zero_le _) (by simpa using i.isLt.trans_le h) ?_
  intro j
  by_cases hj : j ≤ i.val
  · have he := (offset_mono d hj).trans (Nat.le_add_right _ k.val)
    simp [preceding,hj,hj.trans i.isLt.le,he]
  have ht := (ordinal_below d ⟨i,k⟩).trans_le (offset_mono d (Nat.lt_of_not_ge hj))
  change Uniform.offset d i.val + k.val < Uniform.offset d j at ht
  simp [preceding,hj,ht.not_ge]

/-- The zeroth source row is a dummy, independently of the source count. -/
def coordinates (s w : ℕ) (table : ℕ → ℕ) : ℕ → Option (ℕ × ℕ)
  | 0 => none
  | x+1 =>
    let i := search (preceding s table x) w 0
    some (i,x-table i)

variable {p : Parameters} {T : ℝ} {b w : ℕ} (r : ScalarSample p T b)

def indices : r.Replica → Option (ℕ × ℕ)
  | none => none
  | some ⟨i,k⟩ => some (i.val,k.val)

theorem indices_injective : Function.Injective (indices r) := by
  rintro (_|⟨i,k⟩) (_|⟨j,l⟩) e <;> simp [indices] at e ⊢
  obtain ⟨h,e⟩ := e
  have : i = j := Fin.ext h
  subst j
  rw [Fin.ext e]
  exact ⟨rfl,HEq.rfl⟩

theorem inverse (h : p.sources ≤ 2^w) (j : Fin (Fintype.card r.Replica)) :
    coordinates p.sources w (Uniform.offset r.coarse.copies) j.val =
      indices r ((replicaOrder r).symm j) := by
  obtain ⟨a,rfl⟩ := (replicaOrder r).surjective j
  rw [Equiv.symm_apply_apply]
  rcases a with _|⟨i,k⟩
  · rfl
  rw [replicaOrder_some,coordinates,block _ h]
  simp [indices]

end CoulombDynamics.Workspace.Borrow.Lookup
