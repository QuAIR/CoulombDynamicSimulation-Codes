module

public import CoulombDynamics.Endpoints.Maker.Sectors
public import CoulombDynamics.Uniform.Stream.ClockAtKey
public import CoulombDynamics.Uniform.Stream.ClockMarked

/-!
# One laboratory generator on the entire finite clock domain
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Uniform.Clock

open CoulombDynamics.FinalTime

open Execution Model Fermion Returns FinalTime.Maker
open Overhead
open CoulombDynamics.Frame (DyadicSample)

variable {n m g C L k : ℕ} {P : Parameters} {T δ : ℝ} {r : Overhead}

/-- Every bit pattern has a budget, even one outside the requested horizon. -/
theorem instant_bound (i : Key C L) : instant i ≤ (2:ℝ)^(L+2) := by
  unfold instant gridValue
  rw [div_le_iff₀ (by positivity),← pow_add,Int.cast_natCast]
  exact_mod_cast i.isLt.le.trans (Nat.pow_le_pow_right (by decide)
    (by unfold keyBits; omega : keyBits C L ≤ L+2+fine C L))

theorem instant_budget (ht : 0 ≤ T) (hd : 0 < δ)
    (hL : budgetLog n m T δ ≤ L) (i : Key C L) :
    budgetLog n m (instant i) δ ≤ 2*L+3 := by
  obtain ⟨hm,hs⟩ := budgetLog_le.mp hL
  have hi := instant_bound i
  have hv : 1 ≤ (2:ℝ)^(L+2) := one_le_pow₀ (by norm_num)
  have h₀ : 1 + instant i ≤ (1+T) * (2:ℝ)^(L+3) := by
    rw [show L+3 = L+2+1 by rfl,pow_succ]
    nlinarith [mul_nonneg ht (by positivity : 0 ≤ (2:ℝ)^(L+2))]
  have h₁ : (4:ℝ) ≤ 4 * (2:ℝ)^(L+3) :=
    le_mul_of_one_le_right (by norm_num) (one_le_pow₀ (by norm_num))
  refine budgetLog_le.mpr ⟨by omega,?_⟩
  calc
    logSize n m (instant i) δ ≤ logSize n m T δ * (2:ℝ)^(L+3) := by
      unfold logSize
      rw [add_mul,div_mul_eq_mul_div,mul_assoc (↑n * (modes m : ℝ))]
      exact add_le_add h₁ (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left h₀ (by positivity)) hd.le)
    _ ≤ 2^L * (2:ℝ)^(L+3) := mul_le_mul_of_nonneg_right hs (by positivity)
    _ = _ := by rw [← pow_add]; congr 1; omega

def allKeys (r : Overhead) := r.subst (2*Overhead.input+6)

def laboratory (f : Fermions g C r)
    (hi : FinalTime.Instance P n m C T δ) (hL : budgetLog n m T δ ≤ L)
    (s : Supply P T) (e : ∀ i, DyadicSample i δ) (hk : Stop (fun i => (e i).code) k)
    (i : Key C L) :
    Low (Alternating : (Config n m g → ℂ) → Prop) P (instant i) δ (allKeys r L) := by
  have h := instant_nonnegative i
  have hi' : FinalTime.Instance P n m C (instant i) δ :=
    ⟨hi.admissible,hi.electrons,hi.cutoff,h,hi.accuracy,hi.tol⟩
  have hw : r (readIndex n m (atKey s i) e k) ≤ allKeys r L := by
    rw [allKeys,subst_apply]
    exact r.monotone ((readIndex_spec n m h hi.accuracy (atKey s i) e hk).2.trans
      (Nat.add_le_add_right (instant_budget hi.time hi.accuracy hL i) 3))
  exact (f hi' (atKey s i) e k hk).widen h hw

def provider (f : Fermions g C r)
    (hi : FinalTime.Instance P n m C T δ) (hL : budgetLog n m T δ ≤ L)
    (s : Supply P T) (e : ∀ i, DyadicSample i δ) (hk : Stop (fun i => (e i).code) k) :
    MarkedProvider n m g C L (allKeys r) :=
  MarkedProvider.fromBuilt (P:=P) (δ:=δ) (r:=allKeys r)
    (d:=fun i => ⌊gateBound (allKeys r L) n m P (instant i)⌋₊)
    (laboratory f hi hL s e hk)

theorem provider_valid (f : Fermions g C r)
    (hi : FinalTime.Instance P n m C T δ) (hL : budgetLog n m T δ ≤ L)
    (s : Supply P T) (e : ∀ i, DyadicSample i δ) (hk : Stop (fun i => (e i).code) k) :
    Valid P T δ (provider f hi hL s e hk).base :=
  MarkedProvider.fromBuilt_valid (P:=P) (δ:=δ) (r:=allKeys r)
    (d:=fun i => ⌊gateBound (allKeys r L) n m P (instant i)⌋₊)
    (laboratory f hi hL s e hk)

end CoulombDynamics.Uniform.Clock
