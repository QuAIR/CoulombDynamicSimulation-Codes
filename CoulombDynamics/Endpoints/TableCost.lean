module

public import CoulombDynamics.Endpoints.RootPorts

/-!
# Accounting for the array, arithmetic scratch, loading, and the tree
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.FinalTime.Full

open Model Execution CoulombDynamics.Frame

open CoulombDynamics.Partition CoulombDynamics.Partition.ColorWord Matrix
open scoped Matrix.Norms.L2Operator

open Overhead

def packet (g : ℕ) (u : Overhead) : Overhead := 64*(treeBits g+1) + u.subst (treeBits g)

def factor (C g : ℕ) (u : Overhead) : Overhead := perElectron C (16*packet g u)

variable {n m g N Q C H w : ℕ} {u : Overhead}

theorem record_width (hm : m ≤ 2^H) (hg : g ≤ 2^H) :
    Fintype.card (RecordWires m g) ≤ 4*H+6 := by
  have h₁ : Nat.clog 2 (2*m+1) ≤ H+2 := by
    rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2),pow_add]
    have : 0 < 2^H := by positivity
    omega
  have h₂ := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hg
  rw [card_recordWires]
  omega

theorem row_width (hw : w ≤ H) (hm : m ≤ 2^H) (hg : g ≤ 2^H) :
    Fintype.card (Window.Row w m g) ≤ 64*(H+1) := by
  rw [Window.row_count,← card_recordWires]
  have := record_width hm hg
  omega

theorem bus_cost (N : ℕ) (u : Overhead) (hm : m ≤ 2^Q) :
    Fintype.card (Bus N (rowBits Q) m g (Fin (2*N*u (treeBits g Q)))) ≤ 2*N*packet g u Q := by
  obtain ⟨hQ,hg,_,hw,_⟩ := treeBits_big g Q
  have h₁ := row_width hw (hm.trans (Nat.pow_le_pow_right (by decide) hQ))
    (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) hg))
  rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_prod,Fintype.card_fin]
  rw [packet,plus_eval,subst_apply]
  change _ ≤ 2*N*(64*(treeBits g Q+1)+u (treeBits g Q))
  rw [Nat.mul_add]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ h₁) le_rfl

theorem packet_ge (g Q : ℕ) (u : Overhead) : u (treeBits g Q)+8 ≤ packet g u Q := by
  rw [packet,plus_eval,subst_apply]
  change _ ≤ 64*(treeBits g Q+1)+u (treeBits g Q)
  omega

theorem factor_ge (g C Q : ℕ) (u : Overhead) : u (treeBits g Q)+8 ≤ factor C g u Q :=
  (packet_ge g Q u).trans ((Nat.le_mul_of_pos_left _ (by decide : 0 < 16)).trans
    (perElectron.ge C Q (16*packet g u)))

theorem table_length {p W D : ℕ} (hn : n ≤ N) (hs : N ≤ (2+3*C)*n)
    (hw : W ≤ 2*N*packet g u Q)
    (hd : D ≤ packet g u Q) (hp : p ≤ 2*N*u (treeBits g Q)) :
    p + 2*(W + 3*(n*D)) ≤ n*factor C g u Q := by
  apply le_trans _ (perElectron.total (u:=16*packet g u) (Q:=Q) hs)
  rw [times_eval,numeral_eval]
  have hb : n*D ≤ N*packet g u Q := Nat.mul_le_mul hn hd
  have hc := hp.trans (Nat.mul_le_mul_left _ ((Nat.le_add_right _ 8).trans (packet_ge g Q u)))
  rw [Nat.mul_assoc] at hw hc
  conv_rhs => rw [Nat.mul_left_comm]
  change _ ≤ 16*(N*packet g u Q)
  omega

theorem table_depth (hs : N ≤ (2+3*C)*n) :
    3^(treeDepth Q N+1)*u (treeBits g Q)+8 ≤ Mode.full.levels C n Q * factor C g u Q := by
  have h : treeDepth Q N ≤ treeDepth Q ((2+3*C)*n) :=
    Nat.succ_le_succ (Nat.log_mono_right (Nat.mul_le_mul_left _ hs))
  let a := 3^(treeDepth Q N+1)
  have ha : 1 ≤ a := one_le_pow₀ (by decide)
  apply le_trans _ (Nat.mul_le_mul
    (Nat.pow_le_pow_right (by decide : 0 < 3) (Nat.succ_le_succ h))
    (factor_ge g C Q u))
  rw [Nat.mul_add]
  exact Nat.add_le_add le_rfl (Nat.le_mul_of_pos_left _ ha)

theorem table_error (C : ℕ) (hN : 1 ≤ N) :
    (u (treeBits g Q):ℝ) * (N:ℝ)^2 * Real.exp (-(Q:ℝ)/4) ≤
      segmentError (factor C g u) Q N := by
  have hs := (Nat.le_add_right _ 8).trans (factor_ge g C Q u)
  unfold segmentError
  exact mul_le_mul_of_nonneg_right (mul_le_mul (Nat.cast_le.mpr hs)
    (pow_le_pow_right₀ (by exact_mod_cast hN) (by decide)) (by positivity) (by positivity))
    (Real.exp_pos _).le

end CoulombDynamics.FinalTime.Full
