module

public import CoulombDynamics.Workspace.Borrow.Mark
public import CoulombDynamics.Workspace.Borrow.Sampling

/-!
# Actual address tests for the outer partition

The coefficient bits are read from the physical interpolation register.
The field element attached to an address is classical data. No test
reads the momentum or spin of an electron.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Borrow

open Execution
open CoulombDynamics.Partition
set_option synthInstance.maxSize 8192

variable {V I X : Type} {Q P K b w : ℕ} [Fintype X] [DecidableEq X]

def allTests (f : I → Network X Unit) : List I → Network X Unit
  | [] => Network.fixed X 1
  | i :: l => (f i).times (allTests f l)

theorem bit_mul_one (x y : Bit) : x*y = 1 ↔ x = 1 ∧ y = 1 := by
  fin_cases x <;> fin_cases y <;> decide

theorem allTests_run (f : I → Network X Unit) (l : List I) (x : Bits X) :
    (allTests f l).run x () = 1 ↔ ∀ i ∈ l, (f i).run x () = 1 := by
  induction l with
  | nil => simp [allTests]
  | cons i l ih => simp [allTests,bit_mul_one,ih]

theorem allTests_size (f : I → Network X Unit) (l : List I) {s : ℕ}
    (hf : ∀ i, (f i).size ≤ s) : (allTests f l).size ≤ 1+l.length*(s+7) := by
  induction l with
  | nil => simp [allTests]
  | cons i l ih =>
    rw [allTests,Network.size_times,List.length_cons,Nat.succ_mul]
    have := hf i
    omega

def pointCost (d k : ℕ) := 2*(d+k*d) + Seed.BinaryField.networkCost d k +
  3*d + (26*d^2+148*d+21)

variable (D : Seed.BinaryField)

def pointNet (b Q P : ℕ) (r : D.Coords Q P → X) (v : D.carrier) (j : ZMod b) :
    Network X Unit :=
  (((Network.constant X (D.bits v)).fork (Network.route r)).thenNet (D.site (2*Q*P) b) |>.fork
    (Network.constant X (digits D.digits j.val))).thenNet (Network.equal D.digits)

theorem pointNet_size (b Q P : ℕ) (r : D.Coords Q P → X) (v : D.carrier) (j : ZMod b) :
    (pointNet D b Q P r v j).size ≤ pointCost D.digits (2*Q*P) := by
  simp only [pointNet,Network.size_thenNet,Network.size_fork,Network.size_route,
    Network.size_constant,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,pointCost]
  have := D.size_site (2*Q*P) b
  have := Network.size_equal D.digits
  omega

def pointGuard (b Q P : ℕ) (r : D.Coords Q P → X) (z : V → D.carrier)
    (j : ZMod b) (v : V) : Routing.Guard X (pointCost D.digits (2*Q*P)) :=
  ⟨pointNet D b Q P r (z v) j,pointNet_size ..⟩

variable [NeZero b]

theorem pointGuard_test (hb : b < 2^D.digits) (r : D.Coords Q P → X) (z : V → D.carrier)
    (j : ZMod b) (v : V) (x : Bits X) :
    (pointGuard D b Q P r z j v).bit x = 1 ↔ actualColors D b Q P z (x ∘ r) v = j := by
  let u := actualColors D b Q P z (x ∘ r) v
  have hh : digits D.digits u.val = digits D.digits j.val ↔ u = j := by
    rw [← (value_injective _).eq_iff,value_digits,value_digits,
      Nat.mod_eq_of_lt ((ZMod.val_lt u).trans hb),Nat.mod_eq_of_lt ((ZMod.val_lt j).trans hb)]
    exact (ZMod.val_injective b).eq_iff
  unfold Routing.Guard.bit pointGuard
  simp only [pointNet,Network.run_thenNet,Network.run_fork,Network.run_constant,
    Network.run_route,D.run_site hb,Network.run_equal]
  change (if digits D.digits u.val = digits D.digits j.val then (1:Bit) else 0) = 1 ↔ u = j
  simp [hh]

theorem pointGuard_count [Fintype V] (hb : b < 2^D.digits) (r : D.Coords Q P → X)
    (z : V → D.carrier) (j : ZMod b) (x : Bits X) :
    Routing.loadOf (pointGuard D b Q P r z j) x = Load.count (actualColors D b Q P z (x ∘ r)) j := by
  rw [Routing.loadOf,Load.count,Load.records,Finset.card_filter]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  have he := pointGuard_test D hb r z j v x
  unfold Routing.weight
  split
  · rename_i h
    rw [he.mpr h,Fin.val_one]
  rename_i h
  have hn := mt he.mp h
  generalize (pointGuard D b Q P r z j v).bit x = a at hn ⊢
  fin_cases a <;> simp_all

abbrev SignalBits (D : Seed.BinaryField) (Q P K : ℕ) := SignalPlan.Signal (D.Coords Q P) K

def seedAt (S : Type) (K : ℕ) (i : S) : SignalPlan.Signal S K := .inl (.inl (.inl i))

def siteGuards (b Q P K : ℕ) (z : V → D.carrier) :=
  pointGuard D b Q P (seedAt _ K) z

theorem siteGuards_count (hb : b < 2^D.digits) [Fintype V] (z : V → D.carrier)
    (j : ZMod b) (r : Tags (D.Coords Q P) K) :
    Routing.loadOf (siteGuards D b Q P K z j) (tagCode _ _ r) =
      Load.count (actualColors D b Q P z r.1.1) j :=
  pointGuard_count D hb _ _ _ _

end CoulombDynamics.Workspace.Borrow
