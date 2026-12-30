module

public import CoulombDynamics.Partition.CacheDecode

/-!
# Work and word bounds of one cache-cell decoder

Each of the five outputs has quadratic expression size in the common
height parameter. Intermediate integer widths are covered by the
register machine's stack bound.
-/

@[expose] public section

namespace CoulombDynamics.Partition.WidthCache.Generator

open Execution CoulombDynamics.Uniform.Machine
set_option maxHeartbeats 1500000

variable {Q S D w H : ℕ}

def powerRate : Overhead :=
  let v := 2*(Overhead.input+1)
  2+v*(v+207)

def originRate : Overhead := 3*powerRate + 4

def termRate : Overhead := 1024*(originRate+1)

def sizeRate : Overhead := 5*termRate

def factorRate : Overhead := (10+sizeRate+1)*(sizeRate+1)

def registerBits : Overhead := 4*(Overhead.input+1)

def charge : Overhead := factorRate + factorRate * (registerBits+1)

theorem power_le (H : ℕ) {a b : Term} (ha : a.size ≤ 100) (hb : b.size ≤ 100) :
    (power a b (2*(H+1))).size ≤ powerRate H := by
  refine (power_size a b _).trans ?_
  change _ ≤ 2 + (2*(H+1)) * (2*(H+1)+207)
  exact Nat.add_le_add le_rfl (Nat.mul_le_mul_left _ (by omega))

theorem origin_le (H : ℕ) (f i : Term) (hf : f.size ≤ 40) (hi : i.size ≤ 40) :
    (origin H f i).size ≤ originRate H := by
  have h₁ := power_le H (a:=plus order (.lit 3)) (b:=f) (by decide) (by omega)
  have h₂ := power_le H (a:=.lit 4) (b:=i) (by decide) (by omega)
  have h₃ := power_le H (a:=times (.lit 2) order) (b:=plus f i) (by decide)
    (by rw [plus,Expr.size]; omega)
  simp only [origin,quo,times,slots,Expr.size,order] at *
  change _ ≤ 3*Overhead.eval H powerRate+4
  omega

theorem term_le (H : ℕ) (j : Reg) : (program H j).size ≤ termRate H := by
  have h₁ := origin_le H forward inverse (by decide) (by decide)
  have h₂ := origin_le H (bump forward) inverse (by decide) (by decide)
  have h₃ := origin_le H forward (bump inverse) (by decide) (by decide)
  change _ ≤ 1024*(originRate H+1)
  unfold program skip live locate thin narrower
  generalize origin H forward inverse = e₁ at *
  generalize origin H (bump forward) inverse = e₂ at *
  generalize origin H forward (bump inverse) = e₃ at *
  revert j
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i => Fin.elim0 i)))))
  all_goals
    simp only [Matrix.cons_val_zero,Matrix.cons_val_succ,bump,
      order,slots,depth,warm,delta,forward,inverse,index,side,smaller,larger,
      roundedUp,minus,plus,times,quo,rem,Expr.size,
      show Nat.clog 2 (0+1) = 0 by decide,show Nat.clog 2 (1+1) = 1 by decide,
      show Nat.clog 2 (2+1) = 2 by decide,show Nat.clog 2 (3+1) = 2 by decide,
      show Nat.clog 2 (4+1) = 3 by decide] at h₁ h₂ h₃ ⊢
    omega

theorem size_le (H : ℕ) : size (program H) ≤ sizeRate H := by
  rw [size]
  refine (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => term_le H i)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  rfl

theorem factor_le (H : ℕ) : factor (program H) ≤ factorRate H := by
  rw [factor,Fintype.card_fin]
  change _ ≤ (10+sizeRate H+1)*(sizeRate H+1)
  have h := size_le H
  gcongr

theorem charge_le (H : ℕ) :
    instructions (program H) 1 + storage (program H) (registerBits H) ≤ charge H := by
  obtain ⟨h₁,h₂⟩ := CoulombDynamics.Uniform.Machine.costs (program H) 1 (registerBits H)
  rw [Nat.mul_one] at h₁
  exact Nat.add_le_add (h₁.trans (factor_le H))
    (h₂.trans (Nat.mul_le_mul_right _ (factor_le H)))

end CoulombDynamics.Partition.WidthCache.Generator
