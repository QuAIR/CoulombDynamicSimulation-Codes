module

public import CoulombDynamics.Endpoints.FullOutput
public import CoulombDynamics.Partition.Printed
public import CoulombDynamics.Partition.TreeSpec

/-!
# Driving a single complete catalogue through the physical tree
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.FinalTime.Full

open Model Execution CoulombDynamics.Frame

open CoulombDynamics.Partition CoulombDynamics.Partition.ColorWord Matrix
open scoped Matrix.Norms.L2Operator

open scoped Classical
set_option synthInstance.maxSize 2048

variable {n m g q N Q : ℕ} {σ V : Type} {leaf u : Overhead} {δ : ℝ}

theorem drive (hd : Window.Printed leaf u)
    (D : Window.System n m g N (rowBits Q) σ V)
    (j : Fin N ≃ V) (hQ : 128 ≤ Q) (hq : q ≤ Q)
    (hN : 1 ≤ N) (hN' : 2*N ≤ 2^Q) (hm : m ≤ 2^Q)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ ColorWord.step Q)
    (hv : D.Valid (root j) Q (q+1) (1/256) δ)
    {p : Program (Window.LeafBus Q (rowBits Q) m g ⊕ Fin (leaf (treeBits g Q)))}
    (hsrc : Program.Printable (leaf (treeBits g Q)) p) (hl : p.length ≤ leaf (treeBits g Q))
    (hp : Window.Ready D Q (q+1) (1/256) δ (Real.exp (-(Q:ℝ)/4)) p) :
    Realization (Q:=Q) D j u δ := by
  obtain ⟨hx,hg,_,hw,_⟩ := treeBits_big g Q
  have he : Q+1 ≤ rowBits Q := by change _ ≤ 2*Q+2; omega
  obtain ⟨a,_,hgate,hwk,ha,hs,_,hr⟩ := hd (S:=2*N) (P:=q+1) (m:=m) (g:=g) (w:=rowBits Q) (H:=treeBits g Q) hQ he hw hN hN' (by omega) le_rfl
    (hm.trans (Nat.pow_le_pow_right (by decide) hx)) (Nat.lt_two_pow_self.le.trans
      (Nat.pow_le_pow_right (by decide) hg)) (by omega) (by omega) p hl hp.idle
  refine ⟨a,hgate hsrc,hwk,ha,hs,?_⟩
  have h := hr D (ξ:=1/256) (T:=δ) (by norm_num) le_rfl hδ hδ' hp (root j) hv (root_slots j).le
  unfold Window.System.rootInput at h
  unfold input
  exact h

end CoulombDynamics.FinalTime.Full
