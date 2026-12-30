module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Local matrices on named physical qubits

An embedding fixes both the order and the identities of the selected wires.
All remaining wires, including any spectators, carry the identity.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Execution

open Matrix
open scoped Classical Kronecker

abbrev Bit := Fin 2
abbrev Bits (W : Type) := W → Bit
abbrev Operator (W : Type) := Matrix (Bits W) (Bits W) ℂ

variable {U V W : Type}

abbrev Outside (e : U ↪ W) := {i // i ∉ Set.range e}

def rest (e : U ↪ W) (x : Bits W) : Bits (Outside e) := fun i => x i.val

def overwrite (e : U ↪ W) (y : Bits U) (x : Bits W) : Bits W :=
  Function.extend e y x

@[simp] theorem overwrite_inside (e : U ↪ W) (y : Bits U) (x : Bits W) (i : U) :
    overwrite e y x (e i) = y i :=
  e.injective.extend_apply y x i

theorem overwrite_outside (e : U ↪ W) (y : Bits U) (x : Bits W) {i : W}
    (hi : i ∉ Set.range e) : overwrite e y x i = x i :=
  Function.extend_apply' y x i hi

@[simp] theorem overwrite_comp (e : U ↪ W) (y : Bits U) (x : Bits W) :
    overwrite e y x ∘ e = y := funext (overwrite_inside _ _ _)

@[simp] theorem rest_overwrite (e : U ↪ W) (y : Bits U) (x : Bits W) :
    rest e (overwrite e y x) = rest e x :=
  funext fun i => overwrite_outside _ _ _ i.property

theorem bits_ext (e : U ↪ W) {x y : Bits W}
    (h : x ∘ e = y ∘ e) (k : rest e x = rest e y) : x = y := by
  funext w
  by_cases hw : w ∈ Set.range e
  · obtain ⟨i,rfl⟩ := hw
    exact congrFun h i
  · exact congrFun k ⟨w,hw⟩

@[simp] theorem overwrite_self (e : U ↪ W) (x : Bits W) :
    overwrite e (x ∘ e) x = x :=
  bits_ext e (overwrite_comp _ _ _) (rest_overwrite _ _ _)

def separate (e : U ↪ W) : Bits W ≃ Bits U × Bits (Outside e) where
  toFun x := (x ∘ e, rest e x)
  invFun p := overwrite e p.1 (fun w => if h : w ∉ Set.range e then p.2 ⟨w,h⟩ else 0)
  left_inv x := by
    apply bits_ext e (overwrite_comp _ _ _)
    rw [rest_overwrite]
    funext w
    simp [rest, w.property]
  right_inv p := by
    apply Prod.ext
    · dsimp only
      rw [overwrite_comp]
    · dsimp only
      rw [rest_overwrite]
      funext w
      simp [rest, w.property]

theorem rest_eq_iff (e : U ↪ W) (x y : Bits W) :
    rest e x = rest e y ↔ ∀ i, i ∉ Set.range e → x i = y i :=
  ⟨fun h i hi => congrFun h ⟨i,hi⟩, fun h => funext fun i => h i.val i.property⟩

def place (e : U ↪ W) (A : Operator U) : Operator W :=
  Matrix.of fun x y => A (x ∘ e) (y ∘ e) * (if rest e x = rest e y then 1 else 0)

theorem place_apply (e : U ↪ W) (A : Operator U) (x y : Bits W)
    [Decidable (rest e x = rest e y)] :
    place e A x y = A (x ∘ e) (y ∘ e) * (if rest e x = rest e y then 1 else 0) := by
  simp [place]

theorem place_kron (e : U ↪ W) (A : Operator U) [DecidableEq (Bits (Outside e))] :
    place e A = (A ⊗ₖ (1 : Operator (Outside e))).submatrix (separate e) (separate e) := by
  ext x y
  simp only [place_apply, submatrix_apply, kroneckerMap_apply, Matrix.one_apply, separate,
    Equiv.coe_fn_mk]

theorem place_star (e : U ↪ W) (A : Operator U) :
    (place e A)ᴴ = place e Aᴴ := by
  rw [place_kron, conjTranspose_submatrix, conjTranspose_kronecker, conjTranspose_one,
    ← place_kron]

theorem place_id (A : Operator U) : place (Function.Embedding.refl U) A = A := by
  ext x y
  have h : rest (Function.Embedding.refl U) x = rest (Function.Embedding.refl U) y := by
    funext i
    exact False.elim (i.property ⟨i.val,rfl⟩)
  rw [place_apply, ite_eq_left h, mul_one]
  rfl

theorem rest_trans (e : U ↪ V) (f : V ↪ W) (x y : Bits W) :
    rest (e.trans f) x = rest (e.trans f) y ↔
      rest e (x ∘ f) = rest e (y ∘ f) ∧ rest f x = rest f y := by
  simp only [rest_eq_iff, Function.comp_apply]
  constructor
  · intro h
    constructor
    · intro i hi
      apply h
      rintro ⟨j,hj⟩
      exact hi ⟨j, f.injective hj⟩
    · intro i hi
      apply h
      rintro ⟨j,hj⟩
      exact hi ⟨e j,hj⟩
  · rintro ⟨h,k⟩ i hi
    by_cases hf : i ∈ Set.range f
    · obtain ⟨j,rfl⟩ := hf
      apply h
      rintro ⟨a,rfl⟩
      exact hi ⟨a,rfl⟩
    · exact k i hf

theorem place_trans (e : U ↪ V) (f : V ↪ W) (A : Operator U) :
    place f (place e A) = place (e.trans f) A := by
  ext x y
  have h := rest_trans e f x y
  simp only [place_apply, h]
  split_ifs <;> simp_all only [mul_one, mul_zero, and_true, and_false, not_true_eq_false]
  rfl

variable [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]

omit [DecidableEq U] [DecidableEq W] in
@[simp] theorem place_one (e : U ↪ W) : place e 1 = 1 := by
  rw [place_kron, one_kronecker_one, submatrix_one_equiv]

theorem place_mul (e : U ↪ W) (A B : Operator U) :
    place e (A * B) = place e A * place e B := by
  rw [place_kron, place_kron, place_kron, submatrix_mul_equiv, ← mul_kronecker_mul, one_mul]

theorem place_unitary (e : U ↪ W) {A : Operator U} (h : A ∈ unitaryGroup _ ℂ) :
    place e A ∈ unitaryGroup _ ℂ := by
  rw [mem_unitaryGroup_iff]
  change place e A * (place e A)ᴴ = 1
  rw [place_star, ← place_mul, show A * Aᴴ = 1 from h.2, place_one]

theorem place_mulVec (e : U ↪ W) (A : Operator U) (ψ : Bits W → ℂ) (x : Bits W) :
    (place e A *ᵥ ψ) x = ∑ y, A (x ∘ e) y * ψ (overwrite e y x) := by
  let f : Bits U ↪ Bits W :=
    ⟨fun y => overwrite e y x, fun y z h =>
      funext fun i => by simpa using congrFun h (e i)⟩
  let F (z : Bits W) := place e A x z * ψ z
  have h (y : Bits U) : A (x ∘ e) y * ψ (overwrite e y x) = F (f y) := by
    change _ = place e A x (overwrite e y x) * ψ (overwrite e y x)
    rw [place_apply, overwrite_comp, rest_overwrite, ite_eq_left rfl, mul_one]
  change (∑ z, F z) = _
  simp_rw [h]
  rw [← Finset.sum_map]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun z _ hz => ?_
  have hne : rest e x ≠ rest e z := by
    intro he
    apply hz
    refine Finset.mem_map.mpr ⟨z ∘ e, Finset.mem_univ _, ?_⟩
    exact bits_ext e (overwrite_comp _ _ _) ((rest_overwrite e _ _).trans he)
  simp [F, place_apply, hne]

end CoulombDynamics.Execution
