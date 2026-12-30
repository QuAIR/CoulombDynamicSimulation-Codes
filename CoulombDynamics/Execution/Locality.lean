module

public import CoulombDynamics.Execution.Gate

/-!
# Disjoint actions and the untouched subsystem

No purity, product-state, or initialized-workspace hypothesis is needed
for the commutation statement.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Execution

open Matrix
open scoped Classical

variable {U V W : Type}

def Apart (e : U ↪ W) (f : V ↪ W) : Prop := ∀ i j, e i ≠ f j

theorem Apart.symm {e : U ↪ W} {f : V ↪ W} (h : Apart e f) : Apart f e :=
  fun j i => (h i j).symm

theorem Apart.comp {e : U ↪ W} {f : V ↪ W} (h : Apart e f)
    (a : Bits U) (x : Bits W) : overwrite e a x ∘ f = x ∘ f :=
  funext fun j => overwrite_outside e a x (fun ⟨i,hi⟩ => h i j hi)

theorem Apart.swap {e : U ↪ W} {f : V ↪ W} (h : Apart e f)
    (a : Bits U) (b : Bits V) (x : Bits W) :
    overwrite e a (overwrite f b x) = overwrite f b (overwrite e a x) := by
  funext i
  by_cases hi : i ∈ Set.range e
  · obtain ⟨i,rfl⟩ := hi
    rw [overwrite_inside, overwrite_outside f _ _ (fun ⟨j,hj⟩ => h.symm j i hj),
      overwrite_inside]
  by_cases hj : i ∈ Set.range f
  · obtain ⟨j,rfl⟩ := hj
    rw [overwrite_outside e _ _ hi, overwrite_inside, overwrite_inside]
  rw [overwrite_outside e _ _ hi, overwrite_outside f _ _ hj, overwrite_outside f _ _ hj,
      overwrite_outside e _ _ hi]

section
variable [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
  [Fintype W] [DecidableEq W]

theorem place_commute {e : U ↪ W} {f : V ↪ W} (h : Apart e f)
    (A : Operator U) (B : Operator V) : Commute (place e A) (place f B) := by
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  funext x
  simp only [place_mulVec, h.comp, h.symm.comp, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  rw [h.swap, mul_left_comm]

end

namespace Program

def support [DecidableEq W] : Program W → Finset W
  | [] => ∅
  | a :: p => a.support ∪ support p

variable [DecidableEq W]

@[simp] theorem support_nil : support ([] : Program W) = ∅ := rfl

@[simp] theorem support_cons (a : Gate W) (p : Program W) :
    support (a :: p) = a.support ∪ support p := rfl

@[simp] theorem support_append (p q : Program W) :
    support (p ++ q) = support p ∪ support q := by
  induction p with
  | nil => simp
  | cons a p ih => simp [ih, Finset.union_assoc]

@[simp] theorem support_inverse (p : Program W) : support (inverse p) = support p := by
  induction p with
  | nil => simp [inverse]
  | cons a p ih =>
    rw [show inverse (a :: p) = inverse p ++ [a.inverse] by simp [inverse],
      support_append, ih, support_cons, support_nil, Finset.union_empty, Finset.union_comm]
    rfl

theorem card_support (p : Program W) : (support p).card ≤ 2 * p.length := by
  induction p with
  | nil => simp
  | cons a p ih =>
    rw [support_cons, List.length_cons]
    exact (Finset.card_union_le _ _).trans ((add_le_add a.card_support ih).trans
      (le_of_eq (by omega)))

@[simp] theorem support_onWires [DecidableEq U] (e : U ↪ W) (p : Program U) :
    support (onWires e p) = (support p).map e := by
  induction p with
  | nil => simp [onWires]
  | cons a p ih =>
    rw [show onWires e (a :: p) = Gate.map e a :: onWires e p from rfl, support_cons,
      ih, support_cons, Finset.map_union]
    simp only [Gate.map, Gate.support, Finset.map_map]
    rfl

variable [Fintype U] [DecidableEq U] [Fintype W]

theorem avoids_commute (p : Program W) (e : U ↪ W) (h : ∀ i, e i ∉ support p)
    (A : Operator U) : Commute (place e A) (eval p) := by
  induction p with
  | nil => exact Commute.one_right _
  | cons a p ih =>
    rw [eval_cons]
    have he : Apart e a.wires := by
      intro i j hij
      exact h i (Finset.mem_union_left _ ((a.mem_support (e i)).mpr ⟨j,hij.symm⟩))
    exact (ih (fun i hi => h i (Finset.mem_union_right _ hi))).mul_right
      (place_commute he A a.token.matrix)

/-- The Heisenberg observable is unchanged, even on an entangled input. -/
theorem untouched (p : Program W) (e : U ↪ W) (h : ∀ i, e i ∉ support p)
    (A : Operator U) : (eval p)ᴴ * place e A * eval p = place e A := by
  rw [mul_assoc, (avoids_commute p e h A).eq, ← mul_assoc,
    show (eval p)ᴴ * eval p = 1 from (unitary p).1, one_mul]

end Program
end CoulombDynamics.Execution
