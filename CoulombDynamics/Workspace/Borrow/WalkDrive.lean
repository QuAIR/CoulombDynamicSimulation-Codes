module

public import CoulombDynamics.Workspace.Borrow.Physical
public import CoulombDynamics.Partition.Printed

/-!
# Retaining the child controller at the physical clock
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Borrow

open Execution CoulombDynamics.Partition CoulombDynamics.FinalTime
open CoulombDynamics.Partition.ColorWord
open scoped Classical Matrix.Norms.L2Operator
set_option synthInstance.maxSize 65536

variable {n m g q Q S : ℕ} {δ : ℝ} {leaf v : Overhead} {σ : Type}

theorem walk_drive (hd : Window.Printed leaf v) [Fintype σ] (A : Payload n m g (rowBits Q) σ)
    (hQ : 128 ≤ Q) (hq : q ≤ Q)
    (hN : 1 ≤ total n σ) (hN' : 2*total n σ ≤ 2^Q) (hm : m ≤ 2^Q)
    (hS : 1 ≤ S) (hS' : S ≤ 2*total n σ)
    (hδ : 0 ≤ δ) (hδ' : 32*δ ≤ step Q)
    {a : Program (Window.LeafBus Q (rowBits Q) m g ⊕ Fin (leaf (treeBits g Q)))}
    (hsrc : Program.Printable (leaf (treeBits g Q)) a) (hl : a.length ≤ leaf (treeBits g Q))
    (hp : Window.Ready A.system Q (q+1) (1/256) (32*δ) (Real.exp (-(Q:ℝ)/4)) a) :
    ∃ f : Program (Window.Array S (rowBits Q) m g ⊕ Fin (S*childRate g v Q)),
      Program.Printable (childRate g v Q) f ∧ Nonempty (Uniform.Walk S (childRate g v Q) (childRate g v Q) f) ∧
      f.length ≤ S*childRate g v Q ∧
      A.Runs f Q (q+1) (1/256) (32*δ) (Bounds.tolerance (childRate g v) Q (total n σ)) := by
  obtain ⟨hx,hg,_,hw,_⟩ := treeBits_big g Q
  have he : Q+1 ≤ rowBits Q := by change _ ≤ 2*Q+2; omega
  unfold Bounds.tolerance childRate
  rw [Overhead.subst_apply]
  obtain ⟨c,_,hsrc',hc',hc,_,hz,hr⟩ := hd (S:=S) (P:=q+1) (m:=m) (g:=g)
    hQ he hw hN hN' hS hS' (hm.trans (Nat.pow_le_pow_right (by decide) hx))
    (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) hg))
    (by omega) (by omega) a hl (Instances.sends hp.idle)
  refine ⟨c,hsrc' hsrc,hc',hc,by positivity,Instances.sends hz,?_⟩
  intro p hvalid hs
  exact cast_error (hr A.system (ξ:=1/256) (T:=32*δ) (by norm_num)
    le_rfl (by positivity) hδ' hp p hvalid hs)

end CoulombDynamics.Workspace.Borrow
