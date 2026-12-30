module

public import CoulombDynamics.Leaf.Degree
public import CoulombDynamics.Leaf.PathWires
public import CoulombDynamics.Leaf.TapeSize
public import CoulombDynamics.Leaf.Sliced

/-!
# Normalized paths through the first degree crossing

One selector layout works for inverse chains, retained coefficients and
individual discarded words before conjugation. In particular, the binary
side bit of a packed position doubles the number of unpaired labels that
can be addressed. Even a word of degree 2q has room for its whole support.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator
open CoulombDynamics.Frame CoulombDynamics.Model

variable {β : Type*} {k m n g q J : ℕ} {κ D c : ℝ}

theorem position_capacity (q : ℕ) : 2*q+1 ≤ Fintype.card (Position q) := by
  simp only [Position, Choice, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  have := binarySize_ge (q+1)
  omega

/-- Both values of the side bit are available as ordinary label addresses. -/
def Lookup.unpaired (s : Finset β) (a : β) (order : Fin s.card ≃ ↥s)
    (hs : s.card ≤ 2*q+1) : Lookup (Position q) id s := by
  let rank := Execution.Address.number (Position q)
  let read (u : Position q) : Option β :=
    if h : (rank u).val < s.card then some (order ⟨(rank u).val,h⟩).val else none
  apply Lookup.options a read
  intro x hx
  let i := order.symm ⟨x,hx⟩
  let j := Fin.castLE (hs.trans (position_capacity q)) i
  have hi : order i = ⟨x,hx⟩ := order.apply_symm_apply _
  refine ⟨rank.symm j, ?_, ?_⟩
  · change read (rank.symm j) = some x
    unfold read
    rw [rank.apply_symm_apply, dite_eq_left (show j.val < s.card from i.isLt)]
    exact congrArg some (congrArg Subtype.val hi)
  · intro u hu
    unfold read at hu
    split at hu
    next h =>
      have he : (⟨(rank u).val,h⟩ : Fin s.card) = i :=
        order.injective (Subtype.ext ((Option.some.inj hu).trans (congrArg Subtype.val hi).symm))
      apply rank.injective
      rw [rank.apply_symm_apply]
      exact Fin.ext (congrArg (fun v : Fin s.card => v.val) he)
    · contradiction

theorem contributions_id [Fintype β] [DecidableEq β] {ι : Type*}
    (F : Table β ι k) (s : Finset β) : contributions id s F = onSupport F s := by
  simp [contributions,Finset.sum_filter]

variable {σ : Type*} [Fintype σ] [DecidableEq σ] {X : Op n m g} {skew : Bool}

/-- Both bounds refer to the same grouped matrix. The first measures
absolute entry sums and the second includes all binary selector padding. -/
structure FixedBlocks (σ : Type*) [Fintype σ] [DecidableEq σ]
    (q J k : ℕ) (D c : ℝ) (skew : Bool) (X : Op n m g) : Prop where
  decompose : ∃ F : Finset (Label n σ) → Op n m g,
    (∑ s, F s) = X ∧ ∀ s,
      Supported (site σ) s (F s) ∧
      (F s)ᴴ = (if skew then -F s else F s) ∧
      (F s ≠ 0 → 2 ≤ s.card ∧ s.card ≤ k+1) ∧
      EntryBound (F s) (c * (degreeBase m J q / D)^k) ∧
      Nonempty (Scaled (Config n m g) (Tapes m J q k)
        (c * (4 * (errorBase m J q / D))^k) (F s))

set_option synthInstance.maxSize 1024 in
/-- All the compressed matrices use one data embedding. Distinct supports
may have different unitaries on that same padded address space. -/
theorem FixedBlocks.unitary_blocks (h : FixedBlocks σ q J k D c skew X) :
    ∃ F : Finset (Label n σ) → Op n m g,
      (∑ s, F s) = X ∧ ∀ s,
        Supported (site σ) s (F s) ∧
        (F s)ᴴ = (if skew then -F s else F s) ∧
        (F s ≠ 0 → 2 ≤ s.card ∧ s.card ≤ k+1) ∧
        UnitaryPath (Tapes m J q k) (c * (4 * (errorBase m J q / D))^k) (F s) := by
  obtain ⟨F,hX,hF⟩ := h.decompose
  refine ⟨F,hX,?_⟩
  intro s
  obtain ⟨hs,hp,hk,_,⟨B⟩⟩ := hF s
  exact ⟨hs,hp,hk,B.unitary_path⟩

theorem crossing_wires {L : ℕ} (hm : (m:ℝ) ≤ 2^L) (hJ : J ≤ 8+3*L)
    (hk : k ≤ 2*q) :
    Fintype.card (PathWires.Wires (Fin k × Tape.Node m J q)) ≤
      2*q * (3*q+29+7*L) + 2 := by
  rw [PathWires.count,Fintype.card_prod,Fintype.card_fin,Tape.node_count]
  refine Nat.add_le_add_right (Nat.mul_le_mul hk ?_) _
  unfold Tape.nodeSize
  have h₁ := (Tape.ceilLog_le J).trans hJ
  have h₂ := Tape.ceilLog_le (q+1)
  have h₃ := Tape.transfer_le hm
  omega

set_option synthInstance.maxSize 1024 in
/-- A unitary on the exact binary tape with two extra flag wires. -/
theorem FixedBlocks.binary_blocks (h : FixedBlocks σ q J k D c skew X) :
    ∃ F : Finset (Label n σ) → Op n m g,
      (∑ s, F s) = X ∧ ∀ s,
        Supported (site σ) s (F s) ∧
        (F s)ᴴ = (if skew then -F s else F s) ∧
        (F s ≠ 0 → 2 ≤ s.card ∧ s.card ≤ k+1) ∧
        BinaryPath (Fin k × Tape.Node m J q) (c * (4 * (errorBase m J q / D))^k) (F s) := by
  obtain ⟨F,hX,hF⟩ := h.unitary_blocks
  refine ⟨F,hX,?_⟩
  intro s
  obtain ⟨hs,hp,hk,hU⟩ := hF s
  exact ⟨hs,hp,hk,hU.binary (Tape.rows k (Tape.node m J q))⟩

abbrev DynamicSites (s : Finset (Label n σ)) := {i : Fin n // site σ i ∈ s}

omit [Fintype σ] in
theorem dynamic_count (s : Finset (Label n σ)) : Fintype.card (DynamicSites s) ≤ s.card := by
  let e : DynamicSites s ↪ ↥s :=
    ⟨fun i => ⟨site σ i.val,i.property⟩, fun _ _ h =>
      Subtype.ext (Sum.inl.inj (congrArg Subtype.val h))⟩
  exact (Fintype.card_le_of_embedding e).trans_eq (Fintype.card_coe s)

open CoulombDynamics.Partition.Subsystem in
set_option synthInstance.maxSize 1024 in
/-- The block is on the electronic records in the selected support. No
spectator data register is needed for the local matrix. -/
theorem FixedBlocks.local_blocks (h : FixedBlocks σ q J k D c skew X) :
    ∃ F : Finset (Label n σ) → Op n m g,
      (∑ s, F s) = X ∧ ∀ s, F s ≠ 0 →
        2 ≤ s.card ∧ s.card ≤ k+1 ∧ Fintype.card (DynamicSites s) ≤ s.card ∧
        ∃ A : Matrix (DynamicSites s → Record m g) (DynamicSites s → Record m g) ℂ,
          inflate (separate (fun i => site σ i ∈ s) (Record m g)) A = F s ∧
          BinaryPath (Fin k × Tape.Node m J q) (c * (4 * (errorBase m J q / D))^k) A := by
  obtain ⟨F,hX,hF⟩ := h.decompose
  refine ⟨F,hX,?_⟩
  intro s hne
  obtain ⟨hs,_,hk,_,⟨B⟩⟩ := hF s
  have hex : ∃ x y, F s x y ≠ 0 := by
    by_contra! hz
    exact hne (Matrix.ext fun x y => hz x y)
  obtain ⟨x,_,_⟩ := hex
  let e := separate (fun i => site σ i ∈ s) (Record m g)
  let z := (e x).2
  refine ⟨(hk hne).1,(hk hne).2,dynamic_count s,slice e z (F s),?_,?_⟩
  · exact inflate_slice (fun i => site σ i ∈ s) z hs (fun _ hi => hi)
  · exact (B.slice e z).unitary_path.binary (Tape.rows k (Tape.node m J q))

theorem fixed_blocks_of_table (hq : 32 ≤ q) (hJ : 1 ≤ J) (hD : 1 ≤ D)
    (hc : 0 < c) (hk : k ≤ 2*q)
    {F : CollisionTable n m g σ k}
    (hF : TableLaw (site σ) F X (c * (2 * chainRatio m D J)^k) skew)
    (P : ∀ w, Scaled (Config n m g) (Coins m J q k)
      (c * (4 * rate m J D)^k) (F w)) :
    FixedBlocks σ q J k D c skew X := by
  refine ⟨onSupport F,hF.grouped,?_⟩
  intro s
  refine ⟨hF.support s,hF.support_parity s,fun h => hF.support_size h,?_,?_⟩
  · have ha := chainRatio_nonneg m (zero_le_one.trans hD) J
    apply (hF.support_bound_padded (by positivity) (labelWidth_ge hk) s).mono
    rw [mul_left_comm, ← mul_pow, degreeBase_eq]
  by_cases hz : onSupport F s = 0
  · rw [hz]
    exact ⟨Scaled.zero _ _ _⟩
  obtain ⟨hlo,hhi⟩ := hF.support_size hz
  obtain ⟨a,_⟩ := Finset.card_pos.mp (show 0 < s.card by omega)
  let order := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  let L := Lookup.unpaired (q:=q) s a order (by omega)
  let R := ((L.path P).rename (interleave m J q k)).cast
    (b:=c * (assignmentRatio m J q D)^k)
    (by rw [assignmentRatio,mul_left_comm,← mul_pow]) (contributions_id F s)
  have ha := assignmentRatio_pos (m:=m) (q:=q) hJ hD
  have hb := errorBase_pos m hJ q
  have hd := zero_lt_one.trans_le hD
  exact ⟨R.relax (by positivity)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le (assignmentRatio_base hq hJ hD) _) hc.le)
    (by positivity)⟩

def TablePath.castDegree {ι : Type*} [DecidableEq ι] {l : ℕ} {a : ℝ}
    {F : Table β ι k} (P : TablePath m J D a F) (h : k = l) :
    TablePath m J D a (degreeCast h F) := by
  subst l
  exact P

variable (p : Parameters) (S : Charges σ) (hm : 1 ≤ m) (hκ : 4 ≤ κ * p.side^2)
  (hD : 1 ≤ D) (hJ : 1 ≤ J) (hc : Covers (energy κ : Config n m g → ℝ) D J)

include hm hκ hD hJ hc

/-- The commutator construction and the entry estimate use one table.
Each step reuses the same endpoint order in both directions. -/
theorem nested_paths (hX : Nested (energy κ) D (potential p S) k X) :
    ∃ F : CollisionTable n m g σ k,
      TableLaw (site σ) F X (D^2 * (2 * chainRatio m D J)^k) false ∧
      Nonempty (TablePath m J D (rate m J D) F) := by
  have ha := chainRatio_nonneg m (zero_le_one.trans hD) J
  have hb := rate_pos hJ hD m
  have hd := zero_lt_one.trans_le hD
  induction hX with
  | start j =>
    refine ⟨_,(lowTable_law p S hκ hD hc hJ j).mono ?_,⟨?_⟩⟩
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha (by linarith) _) (_root_.sq_nonneg _)
    · intro w
      exact (lowPath p S hm hκ hD hJ hc j w).tag.relax (by positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb.le (by linarith) _) (_root_.sq_nonneg _))
        (by positivity)
  | @step k X hx j ih =>
    obtain ⟨F,hF,⟨P⟩⟩ := ih
    have he : j + 1 + k = k + j + 1 := by omega
    have ht := (((inverseTable_law p S hκ hD hc j).join hF).mono
      (nested_scale ha j k)).cast he
    let Z := TablePath.combine (inversePath p S hm hκ hD hJ hc j) P hb hd
    exact ⟨_, ht.mono (by rw [he]), ⟨TablePath.castDegree Z he⟩⟩

/-- Lemma 3 for each nested word at its first crossing, before conjugation.
The estimate also holds when the word has degree below the cutoff. -/
theorem first_crossing (hq : 32 ≤ q) (hk : k ≤ 2*q)
    (hX : Nested (energy κ) D (potential p S) k X) :
    FixedBlocks σ q J k D (D^2) false X := by
  obtain ⟨F,hF,⟨P⟩⟩ := nested_paths p S hm hκ hD hJ hc hX
  have hd := zero_lt_one.trans_le hD
  have ha := rate_pos hJ hD m
  apply fixed_blocks_of_table hq hJ hD (by positivity) hk hF
  intro w
  exact ((P w).unused (Controls q k)).relax (by positivity)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _)
      (_root_.sq_nonneg _)) (by positivity)

/-- The inverse-chain case has one inverse gap per collision. -/
theorem inverse_blocks (hq : 32 ≤ q) {j : ℕ} (hj : j+1 ≤ 2*q) :
    FixedBlocks σ q J (j+1) D 1 true
      (inverseCoeff (energy κ) D (potential p S : Op n m g) j) := by
  have h := inverse_table_relaxed p S hκ hD hc j
  apply fixed_blocks_of_table hq hJ hD one_pos hj (h.mono (one_mul _).symm.le)
  intro w
  exact (rotationPath p S hm hκ hD hJ hc q j w).cast (one_mul _).symm rfl

/-- The retained conjugation coefficient has exactly one terminal low pass. -/
theorem central_blocks (hq : 32 ≤ q) {j : ℕ} (hj : j+1 ≤ q) :
    FixedBlocks σ q J (j+1) D (D^2) false
      (integratedCoeff (inverseCoeff (energy κ) D (potential p S : Op n m g))
        (lowCoeff (energy κ) D (potential p S)) j) := by
  have hd := zero_lt_one.trans_le hD
  exact fixed_blocks_of_table hq hJ hD (by positivity) (by omega)
    (central_table p S hκ hD hc hJ j) (centerPath p S hm hκ hD hJ hc j (by omega))

end CoulombDynamics.Leaf
