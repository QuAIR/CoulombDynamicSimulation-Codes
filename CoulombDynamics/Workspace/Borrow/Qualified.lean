module

public import CoulombDynamics.Workspace.Borrow.Threshold

/-!
# A complete selection test for the paired array

One constant address, the seed bits, interpolation tag and load counters
determine the selection bit. The accepted-load test bounds the selected
prefix even on samples for which the ideal action is the identity.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Borrow

open Execution
open CoulombDynamics.Partition
open scoped Classical
set_option synthInstance.maxSize 16384

variable {V I : Type} {Q P b w K M : ℕ} [Fintype V] [NeZero b]
  (D : Seed.BinaryField)

def qualifiedCost (d k K w B : ℕ) :=
  tagCost K + fitsCost w B + 7 + pointCost d k + 7

def qualifiedNet (b Q P w : ℕ) [NeZero b] (z : V → D.carrier)
    (i : Fin K) (j : ZMod b) (v : V) :
    Network (Scored (D.Coords Q P) K b w) Unit :=
  ((tagTest _ b w i).times (fitsAll _ K Q (Fintype.card V) b w)).times
    (pointNet D b Q P (fun t => .inl (seedAt _ K t)) (z v) j)

def qualified (Q P w : ℕ) (hb : b ≤ M) (z : V → D.carrier)
    (i : Fin K) (j : ZMod b) (v : V) :
    Routing.Guard (Scored (D.Coords Q P) K b w) (qualifiedCost D.digits (2*Q*P) K w M) where
  net := qualifiedNet D b Q P w z i j v
  size := by
    rw [qualifiedNet,Network.size_times,Network.size_times,qualifiedCost]
    have ht := tagTest_size (D.Coords Q P) b w i
    have hf := fitsAll_size (D.Coords Q P) K Q (Fintype.card V) b w
    have he : fitsCost w b ≤ fitsCost w M := Nat.add_le_add_left (Nat.mul_le_mul_right _ hb) _
    exact Nat.add_le_add_right (Nat.add_le_add
      (Nat.add_le_add_right (Nat.add_le_add ht (hf.trans he)) _) (pointNet_size ..)) _

def Chosen (Q P : ℕ) (z : V → D.carrier) (i : Fin K) (j : ZMod b)
    (r : Tags (D.Coords Q P) K) (v : V) : Prop :=
  accepted D b Q P z i r ∧ actualColors D b Q P z r.1.1 v = j

theorem qualified_test (hb : b ≤ M) (hd : b < 2^D.digits) (hw : Fintype.card V < 2^w)
    (z : V → D.carrier) (i : Fin K) (j : ZMod b) (r : Tags (D.Coords Q P) K) (v : V) :
    (qualified D Q P w hb z i j v).bit (controls D b Q P K w z r) = 1 ↔
      Chosen D Q P z i j r v := by
  have ht : (tagTest _ b w i).run (controls D b Q P K w z r) () = 1 ↔ Enabled i r :=
    tagTest_run i r (Function.uncurry (loadWord (siteGuards D b Q P K z) w (tagCode _ _ r)))
  have he := pointGuard_test D hd (fun t => Sum.inl (seedAt _ K t)) z j v
    (controls D b Q P K w z r)
  unfold Routing.Guard.bit qualified
  simp only [qualifiedNet,Network.run_times,bit_mul_one,ht,fit_scores D hd hw]
  exact and_congr Iff.rfl he

theorem qualified_count [Fintype I] (hb : b ≤ M) (hd : b < 2^D.digits)
    (hw : Fintype.card V < 2^w) (z : V → D.carrier) (i : Fin K) (j : ZMod b)
    (r : Tags (D.Coords Q P) K) (e : I → V) :
    Routing.loadOf (qualified D Q P w hb z i j ∘ e) (controls D b Q P K w z r) =
      (Finset.univ.filter fun t => Chosen D Q P z i j r (e t)).card := by
  rw [Routing.loadOf,Finset.card_filter]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Routing.weight,Function.comp_apply]
  have hh := qualified_test D hb hd hw z i j r (e t)
  split
  · rename_i h
    rw [hh.mpr h,Fin.val_one]
  rename_i h
  have hn := mt hh.mp h
  generalize (qualified D Q P w hb z i j (e t)).bit (controls D b Q P K w z r) = a at hn ⊢
  fin_cases a <;> simp_all

theorem qualified_bound [Fintype I] (hb : b ≤ M) (hd : b < 2^D.digits)
    (hw : Fintype.card V < 2^w) (hz : 64*Q*b ≤ Fintype.card V)
    (z : V → D.carrier) (i : Fin K) (j : ZMod b) (r : Tags (D.Coords Q P) K) (e : I ↪ V) :
    Routing.loadOf (qualified D Q P w hb z i j ∘ e) (controls D b Q P K w z r) ≤
      2*Fintype.card V / b := by
  rw [qualified_count D hb hd hw]
  by_cases h : accepted D b Q P z i r
  · have hr : 64 * (Q : ℝ) ≤ (Fintype.card V : ℝ) / b := by
      rw [le_div_iff₀ (by exact_mod_cast NeZero.pos b : (0:ℝ) < b)]
      exact_mod_cast hz
    have hc := Load.accepted_fits hr h.2 j
    rw [← mul_div_assoc,show (2:ℝ)*Fintype.card V = ↑(2*Fintype.card V) by push_cast; rfl,
      Nat.floor_div_natCast,Nat.floor_natCast] at hc
    refine le_trans ?_ hc
    rw [← Finset.card_map e]
    apply Finset.card_le_card
    intro v hv
    obtain ⟨t,ht,rfl⟩ := Finset.mem_map.mp hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp ht).2.2⟩
  simp [Chosen,h]

end CoulombDynamics.Workspace.Borrow
