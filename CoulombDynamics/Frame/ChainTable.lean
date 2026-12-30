module

public import CoulombDynamics.Frame.Table
public import CoulombDynamics.Frame.Sites

/-!
# The collision chain on a fixed ordered endpoint list

Each table evaluates one assignment of the electronic and source labels.
The recurrence retains the exact signed gap on its own subchain. At most
one low-pass filter can occur, at the end of the distinguished chain.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Frame

open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Model

variable {ι α : Type*}

theorem invGap_sum (E : ι → ℝ) (D : ℝ) (s : Finset α) (X : α → Matrix ι ι ℂ) :
    invGap E D (∑ i ∈ s, X i) = ∑ i ∈ s, invGap E D (X i) := by
  ext i j
  by_cases h : |E i - E j| ≤ D^2 <;> simp [invGap_apply, Matrix.sum_apply, h, Finset.sum_div]

@[simp] theorem low_zero (E : ι → ℝ) (D : ℝ) : low E D (0 : Matrix ι ι ℂ) = 0 := by
  ext
  simp [low_apply]

@[simp] theorem invGap_zero (E : ι → ℝ) (D : ℝ) : invGap E D (0 : Matrix ι ι ℂ) = 0 := by
  ext
  simp [invGap_apply]

variable {n m g : ℕ} {σ : Type*}

/-- A finite ordered collision assignment on the physical system. -/
abbrev CollisionTable (n m g : ℕ) (σ : Type*) (k : ℕ) :=
  Table (Label n σ) (Config n m g) k

variable (p : Parameters) (S : Charges σ) (κ D : ℝ)

def oneCollision : CollisionTable n m g σ 1 := fun w => collision p S (w 0)

def rawTable : (j : ℕ) → CollisionTable n m g σ (j + 1)
  | 0 => oneCollision p S
  | j + 1 => joinTable (fun w => invGap (energy κ) D (rawTable j w)) (oneCollision p S)

def inverseTable (j : ℕ) : CollisionTable n m g σ (j + 1) :=
  fun w => invGap (energy κ) D (rawTable p S κ D j w)

def lowTable (j : ℕ) : CollisionTable n m g σ (j + 1) :=
  fun w => low (energy κ) D (rawTable p S κ D j w)

theorem rawTable_succ (j : ℕ) :
    (rawTable p S κ D (j + 1) : CollisionTable n m g σ (j + 2)) =
      joinTable (inverseTable p S κ D j) (oneCollision p S) := rfl

theorem sum_oneCollision [Fintype σ] :
    ∑ w, (oneCollision p S w : Op n m g) = potential p S := by
  exact Equiv.sum_comp (Equiv.funUnique (Fin 1) (Edge n σ))
    (collision (m := m) (g := g) p S)

theorem sum_rawTable [Fintype σ] (j : ℕ) :
    ∑ w, (rawTable p S κ D j w : Op n m g) = chain (energy κ) D (potential p S) j := by
  induction j with
  | zero => exact sum_oneCollision p S
  | succ j ih =>
    rw [rawTable_succ, sum_joinTable, sum_oneCollision, chain_succ, ← ih, invGap_sum]
    rfl

theorem rawTable_adjoint (j : ℕ) : ∀ w,
    (rawTable p S κ D j w : Op n m g)ᴴ = rawTable p S κ D j w := by
  induction j with
  | zero => exact fun w => collision_adjoint _ _ _
  | succ j ih =>
    rw [rawTable_succ]
    apply forall_append
    intro v w
    rw [joinTable_append, bracket_adjoint, oneCollision, collision_adjoint,
      inverseTable, invGap_adjoint, ih]
    simp [bracket]
    abel

theorem rawTable_locality [DecidableEq σ] (j : ℕ) : ∀ w,
    OnAssignment (site σ) w (rawTable p S κ D j w : Op n m g) := by
  have h₀ : ∀ w, OnAssignment (site σ) w (oneCollision p S w : Op n m g) := by
    intro w
    constructor
    · rw [touched_one]
      exact collision_supported p S (w 0)
    · intro hn
      have h : (w 0).1 ≠ (w 0).2 := by
        intro hh
        apply hn
        change (collision p S ((w 0).1, (w 0).2) : Op n m g) = 0
        rw [hh, collision_loop]
      simp [touched_one, h]
  induction j with
  | zero => exact h₀
  | succ j ih =>
    rw [rawTable_succ]
    apply forall_append
    intro v w
    rw [joinTable_append]
    exact ((ih v).map (supported_invGap (ih v).supported κ D)
      (fun hz => by rw [hz, invGap_zero])).join (h₀ w)

/-- The extra factor two for nested commutators is kept separate from
the path constant. -/
def chainRatio (m : ℕ) (D : ℝ) (J : ℕ) := pathRatio D (bareScale m) J

theorem chainRatio_nonneg (m : ℕ) {D : ℝ} (hD : 0 ≤ D) (J : ℕ) :
    0 ≤ chainRatio m D J := pathRatio_nonneg hD (bareScale_pos _).le _

variable {κ D} {J : ℕ}

theorem rawTable_bound (hκ : 4 ≤ κ * p.side^2) (hD : 1 ≤ D)
    (hc : Covers (energy κ : Config n m g → ℝ) D J) (j : ℕ) :
    ∀ w, OpenEnvelope (energy κ) D ((chainRatio m D J)^j * (2 * bareScale m * D))
      (rawTable p S κ D j w : Op n m g) := by
  have h₀ (w) : LeafEnvelope (energy κ) (bareScale m) (oneCollision p S w : Op n m g) :=
    fun _ hw => collision_window_bound p S _ hκ hw
  induction j with
  | zero =>
    rw [pow_zero, one_mul]
    exact fun w => (h₀ w).start hD
  | succ j ih =>
    rw [rawTable_succ, pow_succ', mul_assoc]
    apply forall_append
    intro v w
    rw [joinTable_append]
    exact (ih v).step hD hc (h₀ w)

variable [Fintype σ] [DecidableEq σ]

theorem inverseTable_law (hκ : 4 ≤ κ * p.side^2) (hD : 1 ≤ D)
    (hc : Covers (energy κ : Config n m g → ℝ) D J) (j : ℕ) :
    TableLaw (site σ) (inverseTable p S κ D j : CollisionTable n m g σ (j + 1))
      (inverseCoeff (energy κ) D (potential p S) j) ((chainRatio m D J)^(j + 1)) true where
  total := by
    rw [inverseCoeff, ← sum_rawTable, invGap_sum]
    rfl
  locality w := by
    have h := rawTable_locality (m := m) (g := g) p S κ D j w
    exact h.map (supported_invGap h.supported κ D) (fun hz => by rw [inverseTable, hz, invGap_zero])
  parity w := by
    rw [inverseTable, invGap_adjoint, rawTable_adjoint]
    rfl
  bound w := (rawTable_bound p S hκ hD hc j w).inverse_path hD (bareScale_pos _).le hc

theorem lowTable_law (hκ : 4 ≤ κ * p.side^2) (hD : 1 ≤ D)
    (hc : Covers (energy κ : Config n m g → ℝ) D J) (hJ : 1 ≤ J) (j : ℕ) :
    TableLaw (site σ) (lowTable p S κ D j : CollisionTable n m g σ (j + 1))
      (lowCoeff (energy κ) D (potential p S) j) (D^2 * (chainRatio m D J)^(j + 1)) false where
  total := by
    rw [lowCoeff, ← sum_rawTable, low_sum]
    rfl
  locality w := by
    have h := rawTable_locality (m := m) (g := g) p S κ D j w
    exact h.map (supported_low h.supported κ D) (fun hz => by rw [lowTable, hz, low_zero])
  parity w := by
    rw [lowTable, low_adjoint, rawTable_adjoint]
    rfl
  bound w := (rawTable_bound p S hκ hD hc j w).low_path hD (bareScale_pos _).le hJ

end CoulombDynamics.Frame
