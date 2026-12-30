module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Workspace.Borrow.Selectors

/-!
# The exact whole-coloring rejection and activation tests

Static caps are computed by a bounded search using only integer
comparisons. Every branch compares all counters, including empty colors.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Borrow

open Execution
open CoulombDynamics.Partition
set_option synthInstance.maxSize 16384

variable {X S V I : Type} {Q N b w P K : ℕ}

def threshold (Q N b : ℕ) : ℕ :=
  Nat.findGreatest (fun a => ¬ (N < a*b ∧ 64*Q*N*b < (a*b-N)^2)) N

theorem threshold_le (Q N b : ℕ) : threshold Q N b ≤ N :=
  Nat.findGreatest_le _

theorem threshold_iff [NeZero b] {a : ℕ} (ha : a ≤ N) :
    a ≤ threshold Q N b ↔ ¬Load.tooMany Q N b a := by
  refine ⟨fun h => ?_,fun h => Nat.le_findGreatest ha h⟩
  have h₀ : ¬Load.tooMany Q N b (threshold Q N b) := by
    unfold threshold Load.tooMany
    exact Nat.findGreatest_spec (P:=fun u => ¬(N < u*b ∧ 64*Q*N*b < (u*b-N)^2))
      (Nat.zero_le N) (by simp)
  rw [Load.tooMany_iff _ _ _ _ (NeZero.pos b)] at h₀ ⊢
  exact fun he => h₀ (he.trans_le (Nat.cast_le.mpr h))

variable [Fintype X] [DecidableEq X]

def inRange (w t : ℕ) (read : Fin w → X) : Network X Unit :=
  ((Network.constant X (digits w t)).fork (Network.route read)).thenNet (Network.ge w)

theorem inRange_size (w t : ℕ) (read : Fin w → X) :
    (inRange w t read).size ≤ 13*w^2 + 76*w + 7 := by
  simp only [inRange,Network.size_thenNet,Network.size_fork,Network.size_constant,
    Network.size_route,Fintype.card_sum,Fintype.card_fin]
  have := Network.size_ge w
  omega

theorem inRange_run {t a : ℕ} (ht : t < 2^w) (ha : a < 2^w)
    (read : Fin w → X) (x : Bits X) (hx : x ∘ read = digits w a) :
    (inRange w t read).run x () = 1 ↔ a ≤ t := by
  rw [inRange,Network.run_thenNet,Network.run_fork,Network.run_route,hx,
    Network.run_constant,Network.run_ge,value_digits,value_digits,
    Nat.mod_eq_of_lt ht,Nat.mod_eq_of_lt ha]
  simp

abbrev Scored (S : Type) (K b w : ℕ) := SignalPlan.Signal S K ⊕ Scores (ZMod b) w

variable [Fintype S] [DecidableEq S] [NeZero b]

def fitsAll (S : Type) [Fintype S] [DecidableEq S] (K Q N b w : ℕ) [NeZero b] :
    Network (Scored S K b w) Unit :=
  allTests (fun j : ZMod b => inRange w (threshold Q N b) (fun t => Sum.inr (j,t)))
    (Address.entries _)

def fitsCost (w b : ℕ) := 1+b*(13*w^2+76*w+7+7)

theorem fitsAll_size (S : Type) [Fintype S] [DecidableEq S] (K Q N b w : ℕ) [NeZero b] :
    (fitsAll S K Q N b w).size ≤ fitsCost w b := by
  refine (allTests_size _ _ (fun j => inRange_size _ _ _)).trans_eq ?_
  simp only [Address.length,ZMod.card,fitsCost]

def tagTest (S : Type) [Fintype S] [DecidableEq S] (b w : ℕ) [NeZero b] (i : Fin K) :
    Network (Scored S K b w) Unit :=
  let p := ((Network.route (fun j : Fin (K+1) => Sum.inl (Sum.inl (Sum.inl (Sum.inr j))))).fork
    (Network.constant _ (Wall.label K (.inl i)))).thenNet (Network.equal (K+1))
  let a := (Network.bit (Sum.inl (Sum.inl (Sum.inr ())))).negate
  let c := (Network.bit (Sum.inl (Sum.inr ()))).negate
  (a.times c).times p

def tagCost (K : ℕ) := 26*(K+1)^2 + 152*(K+1) + 47

theorem tagTest_size (S : Type) [Fintype S] [DecidableEq S] (b w : ℕ) [NeZero b] (i : Fin K) :
    (tagTest S b w i).size ≤ tagCost K := by
  simp only [tagTest,Network.size_thenNet,Network.size_fork,Network.size_constant,
    Network.size_route,Fintype.card_sum,Fintype.card_fin,Network.size_times,
    Network.size_negate,Network.size_bit,tagCost]
  have := Network.size_equal (K+1)
  omega

theorem flip_eq_one (a : Bit) : a+1 = 1 ↔ a = 0 := by fin_cases a <;> decide

theorem tagTest_run (i : Fin K) (r : Tags S K) (y : Bits (Scores (ZMod b) w)) :
    (tagTest S b w i).run (Sum.elim (tagCode S K r) y) () = 1 ↔ Enabled i r := by
  let v := Tag.digits.symm r.2
  have he : v.1 = 0 ∧ v.2 = 0 ↔ r.2 = 0 := by
    have hh := Tag.digits_zero v.1 v.2
    rw [Prod.mk.eta,show Tag.digits v = r.2 from Tag.digits.apply_symm_apply _] at hh
    exact hh.symm
  simp only [tagTest,Network.run_times,bit_mul_one,Network.run_negate,flip_eq_one,
    Network.run_bit,Network.run_thenNet,Network.run_fork,Network.run_route,
    Network.run_constant,Network.run_equal]
  change ((v.1 = 0 ∧ v.2 = 0) ∧
    (if Wall.label K r.1.2 = Wall.label K (.inl i) then (1:Bit) else 0) = 1) ↔ _
  simp [he,(Wall.label K).injective.eq_iff,Enabled]

variable (D : Seed.BinaryField) [Fintype V]

def controls (b Q P K w : ℕ) [NeZero b] (z : V → D.carrier) :
    Tags (D.Coords Q P) K ↪ Bits (Scored (D.Coords Q P) K b w) :=
  enriched (siteGuards D b Q P K z) w (tagCode _ _)

theorem fit_scores (hb : b < 2^D.digits) (hw : Fintype.card V < 2^w) (z : V → D.carrier)
    (r : Tags (D.Coords Q P) K) :
    (fitsAll (D.Coords Q P) K Q (Fintype.card V) b w).run (controls D b Q P K w z r) () = 1 ↔
      ¬Load.rejected Q ((Fintype.card V : ℝ)/b) (actualColors D b Q P z r.1.1) := by
  rw [fitsAll,allTests_run,Load.rejected_iff Q _ b (NeZero.pos b),not_exists]
  simp only [Address.mem,forall_true_left]
  apply forall_congr'
  intro j
  have h := Routing.loadOf_le (siteGuards D b Q P K z j) (tagCode _ _ r)
  rw [siteGuards_count D hb] at h
  refine (inRange_run ((threshold_le Q _ b).trans_lt hw) (h.trans_lt hw) _ _ ?_).trans
    (threshold_iff h)
  rw [← siteGuards_count D hb]
  rfl

end CoulombDynamics.Workspace.Borrow
