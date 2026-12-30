module

public import CoulombDynamics.Workspace.Borrow.PairSpace

/-!
# Orthogonal projection onto the paired sector

One factor projects a single pair onto its negative exchange eigenspace.
Different factors commute. Their product fixes exactly the inputs on
which the donor circuit is guaranteed to work.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Borrow

open Execution Matrix
open CoulombDynamics.Model (Config Op permOp)
open scoped Matrix.Norms.L2Operator

variable {n m g : ℕ} {I : Type} (p : I × Bool ↪ Fin n)

def pairSwap (i : I) := Equiv.swap (p (i,false)) (p (i,true))

theorem pairSwap_twice {R : Type} (i : I) (x : Fin n → R) :
    (x ∘ pairSwap p i) ∘ pairSwap p i = x := by
  funext j
  exact congrArg x ((pairSwap p i).apply_symm_apply j)

theorem pairSwap_commute (i j : I) :
    pairSwap p i ∘ pairSwap p j = pairSwap p j ∘ pairSwap p i := by
  by_cases h : i = j
  · rw [h]
  have he (b : Bool) : pairSwap p i (p (j,b)) = p (j,b) := by
    apply Equiv.swap_apply_of_ne_of_ne <;> exact p.injective.ne (by simp [Ne.symm h])
  have hh := (pairSwap p i).injective.swap_comp (p (j,false)) (p (j,true))
  rw [he,he] at hh
  exact hh.symm

def exchangeOp (i : I) (m g : ℕ) : Op n m g :=
  Matrix.of fun x y => if x ∘ pairSwap p i = y then 1 else 0

theorem exchangeOp_self (i : I) : (exchangeOp p i m g)ᴴ = exchangeOp p i m g := by
  ext x y
  have h : y ∘ pairSwap p i = x ↔ x ∘ pairSwap p i = y := by
    constructor <;> intro he <;> rw [← he,pairSwap_twice]
  simp [exchangeOp,h]

theorem exchangeOp_left (i : I) (W : Op n m g) (x y : Config n m g) :
    (exchangeOp p i m g * W) x y = W (x ∘ pairSwap p i) y := by
  simp [Matrix.mul_apply,exchangeOp]

theorem exchangeOp_apply (i : I) (ψ : Config n m g → ℂ) (x : Config n m g) :
    (exchangeOp p i m g *ᵥ ψ) x = ψ (x ∘ pairSwap p i) := by
  simp [Matrix.mulVec,dotProduct,exchangeOp]

theorem exchangeOp_right (i : I) (W : Op n m g) (x y : Config n m g) :
    (W * exchangeOp p i m g) x y = W x (y ∘ pairSwap p i) := by
  have h := congrArg star (exchangeOp_left p i Wᴴ y x)
  rw [← Matrix.conjTranspose_apply,Matrix.conjTranspose_mul,exchangeOp_self,
    Matrix.conjTranspose_conjTranspose,← Matrix.conjTranspose_apply,
    Matrix.conjTranspose_conjTranspose] at h
  exact h

theorem exchangeOp_respects (i : I) : Respects p (exchangeOp p i m g) := by
  intro j
  ext x y
  have he : (x ∘ pairSwap p j) ∘ pairSwap p i = y ∘ pairSwap p j ↔
      x ∘ pairSwap p i = y := by
    rw [Function.comp_assoc,pairSwap_commute,← Function.comp_assoc]
    exact (pairSwap p j).surjective.injective_comp_right.eq_iff
  change (if (x ∘ pairSwap p j) ∘ pairSwap p i = y ∘ pairSwap p j then (1:ℂ) else 0) =
    (if x ∘ pairSwap p i = y then 1 else 0)
  simp only [he]

def oddPart (i : I) (m g : ℕ) : Op n m g := (1/2 : ℂ) • (1 - exchangeOp p i m g)

theorem oddPart_self (i : I) : (oddPart p i m g)ᴴ = oddPart p i m g := by
  simp [oddPart,exchangeOp_self]

theorem oddPart_respects (i : I) : Respects p (oddPart p i m g) := by
  intro j
  rw [oddPart,map_smul,map_sub,map_one,exchangeOp_respects p i j]

theorem oddPart_commute (i : I) {W : Op n m g} (hW : Respects p W) :
    Commute (oddPart p i m g) W := by
  have he : exchangeOp p i m g * W = W * exchangeOp p i m g := by
    ext x y
    rw [exchangeOp_left,exchangeOp_right]
    have hh := congrArg (fun M : Op n m g => M x (y ∘ pairSwap p i)) (hW i)
    change W (x ∘ pairSwap p i) ((y ∘ pairSwap p i) ∘ pairSwap p i) =
      W x (y ∘ pairSwap p i) at hh
    rw [pairSwap_twice] at hh
    exact hh
  unfold Commute SemiconjBy
  rw [oddPart,smul_mul_assoc,mul_smul_comm,sub_mul,mul_sub,one_mul,mul_one,he]

theorem oddPart_apply (i : I) (ψ : Config n m g → ℂ) (x : Config n m g) :
    (oddPart p i m g *ᵥ ψ) x = 1/2 * (ψ x - ψ (x ∘ pairSwap p i)) := by
  rw [oddPart,Matrix.smul_mulVec,Matrix.sub_mulVec,Matrix.one_mulVec,
    Pi.smul_apply,Pi.sub_apply,exchangeOp_apply]
  rfl

def oddProduct (m g : ℕ) : List I → Op n m g
  | [] => 1
  | i :: l => oddPart p i m g * oddProduct m g l

theorem oddProduct_respects (l : List I) : Respects p (oddProduct p m g l) := by
  induction l with
  | nil => exact Respects.one p
  | cons i l ih => exact (oddPart_respects p i).mul ih

theorem oddProduct_self (l : List I) : (oddProduct p m g l)ᴴ = oddProduct p m g l := by
  induction l with
  | nil => simp [oddProduct]
  | cons i l ih =>
    rw [oddProduct,Matrix.conjTranspose_mul,ih,oddPart_self,
      (oddPart_commute p i (oddProduct_respects p l)).eq]

theorem oddProduct_commute (l : List I) {W : Op n m g} (hW : Respects p W) :
    Commute (oddProduct p m g l) W := by
  induction l with
  | nil => exact Commute.one_left _
  | cons i l ih => exact (oddPart_commute p i hW).mul_left ih

theorem oddProduct_apply (l : List I) (ψ : Config n m g → ℂ) (i : I) (hi : i ∈ l)
    (x : Config n m g) :
    (oddProduct p m g l *ᵥ ψ) (x ∘ pairSwap p i) = -(oddProduct p m g l *ᵥ ψ) x := by
  induction l generalizing ψ with
  | nil => simp at hi
  | cons j l ih =>
    rcases List.mem_cons.mp hi with rfl | he
    · rw [oddProduct,← Matrix.mulVec_mulVec,oddPart_apply,oddPart_apply,pairSwap_twice]
      ring
    rw [oddProduct,(oddPart_commute p j (oddProduct_respects p l)).eq,← Matrix.mulVec_mulVec]
    exact ih _ he

theorem oddProduct_fixed (l : List I) {ψ : Config n m g → ℂ} (hp : Paired p ψ) :
    oddProduct p m g l *ᵥ ψ = ψ := by
  induction l with
  | nil => simp [oddProduct]
  | cons i l ih =>
    rw [oddProduct,← Matrix.mulVec_mulVec,ih]
    funext x
    rw [oddPart_apply,pairSwap,hp i]
    ring

variable [Fintype I]

def pairedProjector (m g : ℕ) : Op n m g := oddProduct p m g Finset.univ.toList

theorem pairedProjector_self (m g : ℕ) : (pairedProjector p m g)ᴴ = pairedProjector p m g :=
  oddProduct_self ..

theorem pairedProjector_commute {W : Op n m g} (hW : Respects p W) :
    Commute (pairedProjector p m g) W :=
  oddProduct_commute p _ hW

theorem pairedProjector_apply (ψ : Config n m g → ℂ) :
    Paired p (pairedProjector p m g *ᵥ ψ) :=
  fun i => oddProduct_apply p _ ψ i (by simp)

theorem pairedProjector_fixed {ψ : Config n m g → ℂ} (hp : Paired p ψ) :
    pairedProjector p m g *ᵥ ψ = ψ :=
  oddProduct_fixed p _ hp

theorem pairedProjector_idem (m g : ℕ) :
    pairedProjector p m g * pairedProjector p m g = pairedProjector p m g := by
  apply on_basis
  intro i
  rw [← mulVec_mulVec,pairedProjector_fixed _ (pairedProjector_apply p _)]

theorem norm_pairedProjector_le (m g : ℕ) : ‖pairedProjector p m g‖ ≤ 1 :=
  IsStarProjection.norm_le ⟨pairedProjector_idem p m g,pairedProjector_self p m g⟩

end CoulombDynamics.Workspace.Borrow
