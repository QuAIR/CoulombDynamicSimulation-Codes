module

public import CoulombDynamics.Leaf.Quantity
public import CoulombDynamics.Leaf.Builder

/-!
# Saving and using a kinetic snapshot across a nested walk

A reserved slot is written once, preserved by the nested program,
then read by a pure score update. No earlier slot is modified.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator

open CoulombDynamics.Model CoulombDynamics.Frame
open scoped Classical


open CoulombDynamics.Leaf.Expr
namespace Walk
variable {I : Type} {m q k a b : ℕ}
  {σ : I → ℤ} {c d : Script I (Register q)} {U W : Walk m (Position q)}
  {x : Position q → Lattice} {r : Reel m} {z : Memo q}

def save (I : Type) (i : Mark q) : Update I (Register q) where
  write j := if j = .inr (.inr i) then measure I q else var (.inr j)
  factor := PolarExpr.scalar 1

def recordFactor (p : PolarExpr (Wire I q)) : Update I (Register q) where
  write j := var (.inr j)
  factor := p

theorem save_next (i : Mark q) :
    (save I i).next σ (store x r z) = store x r (Function.update z i (quantity x:ℤ)) := by
  funext j
  rcases j with (u|v|j)
  · rfl
  · rfl
  · by_cases h : j = i <;> simp [save,Update.next,transfer,measure_eval,store,h]

theorem save_value (i : Mark q) :
    (save I i).value σ (store x r z) = Polar.scalar 1 := by
  simp [save,Update.value]

theorem save_fits (I : Type) (i : Mark q) :
    Script.Fits [save I i] 1 (measureCost q+6) := by
  apply Script.Fits.one
  constructor
  · intro j
    simp only [save]
    split
    · exact (measure_weight I q).trans (Nat.le_add_right _ _)
    · rw [weight_var]; omega
  · exact Nat.le_add_left 6 _

theorem factor_fits {p : PolarExpr (Wire I q)} (h : p.width ≤ b) :
    Script.Fits [recordFactor p] 1 (b+1) :=
  Script.Fits.one ⟨fun _ => Nat.succ_le_succ (Nat.zero_le _),h.trans (Nat.le_succ _)⟩

theorem Performs.snapshot (h : Performs k (a+1) σ c U)
    (ha : a < 2*q+4) (p : PolarExpr (Wire I q))
    (f : (Position q → Lattice) → (Position q → Lattice) → Polar)
    (he : ∀ x y (r : Reel m) (z : Memo q), z ⟨a,ha⟩ = quantity x →
      p.read (Sum.elim σ (store y r z)) = f x y) :
    Performs k a σ ([save I ⟨a,ha⟩]++c++[recordFactor p])
      (U.adjust (fun x y u => u.combine (f x y))) := by
  intro hl x r z hx hz
  let i : Mark q := ⟨a,ha⟩
  let z₀ := Function.update z i (quantity x:ℤ)
  have hz₀ := hx.save_small hl i hz
  obtain ⟨z₁,hy,hz₁,hkeep,hs⟩ := h hl x r z₀ hx hz₀
  have hi : z₁ i = quantity x := (hkeep i (Nat.lt_succ_self a)).trans
    (Function.update_self _ _ _)
  refine ⟨z₁,hy,hz₁,?_,?_⟩
  · intro j hj
    have hji : j ≠ i := fun h' => (Nat.ne_of_lt hj) (congrArg Fin.val h')
    exact (hkeep j (by omega)).trans (Function.update_of_ne hji _ _)
  · have h₀ := Script.Run.one (u:=save I i) (σ:=σ) (hx.store_small hl r hz)
      (by rw [save_next]; exact hx.store_small hl r hz₀)
    rw [save_next,save_value] at h₀
    have h₁ := Script.Run.one (u:=recordFactor p) (σ:=σ)
      (hy.store_small hl (U x r).address hz₁) (hy.store_small hl (U x r).address hz₁)
    have h' := (h₀.append hs).append h₁
    rw [Polar.one_combine,show (recordFactor p).value σ
      (store (U x r).data (U x r).address z₁) = f x (U x r).data from he _ _ _ _ hi] at h'
    exact h'

variable {X : Type*} {E : X → I → ℤ} {F : X → Walk m (Position q)}

def Builds.snapshot (h : Builds E (a+1) b F) {v : ℕ} (ha : a < 2*q+4)
    (p : PolarExpr (Wire I q)) (hp : p.width ≤ v)
    (f : X → (Position q → Lattice) → (Position q → Lattice) → Polar)
    (he : ∀ u x y (r : Reel m) (z : Memo q), z ⟨a,ha⟩ = quantity x →
      p.read (Sum.elim (E u) (store y r z)) = f u x y) :
    Builds E a (b+measureCost q+v+8)
      (fun u => (F u).adjust (fun x y z => z.combine (f u x y))) := by
  obtain ⟨c,hc,h⟩ := h
  let n := b+measureCost q+v+8
  have h₁ := (save_fits I (⟨a,ha⟩ : Mark q)).mono le_rfl (show _ ≤ n by unfold n; omega)
  have h₂ := hc.mono le_rfl (show _ ≤ n by unfold n; omega)
  have h₃ := (factor_fits hp).mono le_rfl (show _ ≤ n by unfold n; omega)
  exact ⟨_,((h₁.append h₂).append h₃).mono (by omega) le_rfl,
    fun u k => (h u k).snapshot ha p (f u) (he u)⟩

end Walk
end CoulombDynamics.Leaf
