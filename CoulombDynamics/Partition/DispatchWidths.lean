module

public import CoulombDynamics.Partition.ClassicalPlan
public import CoulombDynamics.Partition.RatesPoly

/-!
# Uniform wire counts and field polynomial costs for dispatch
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.Window.Dispatch.Costs

open Workspace Workspace.Network Execution ColorWord ControlWord Natural Parallel
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 640000

variable {n m g N Q P S R w k : ℕ} {J V σ : Type}

open Execution.Overhead

variable {H : ℕ}

structure Room (N Q P w H : ℕ) : Prop extends Widths N Q w where
  log : 2*N ≤ 2^Q
  samples : P ≤ Q+1
  storage : w ≤ H

def tags : Overhead := 2*input
def colors : Overhead := 8192*input^4
def seed : Overhead := 88*input^3
def volumeKey : Overhead := seed + tags + 3
def header : Overhead := 1+(1+(1+5*input))
def start : Overhead := header + volumeKey
def ledgerBits : Overhead := input + input
def rowsBits : Overhead := colors * input
def ticketBits : Overhead := start + (ledgerBits + (rowsBits + rowsBits))
def output : Overhead := input + (input + (header + (tags + 1)))

def gates (d k : Overhead) :=
  let a := d + k*(6*d + d*(6+d+1) + d*(1+d*(1+d*(17+4)+4)+d+1))
  a + (104*d^3 + 324*d^2 + 53*d) + d

def identify (r : Overhead) := 26*(r+1)^2+156*(r+1)+21

def tintFee : Overhead :=
  let d := seed
  let k := 2*input*(input+1)
  let r := tags
  let w := input
  let a := w+d+w+k*d + gates d k + (d+k*d) + w+d
  let b := (k*d+r+3) + identify r + (k*d+r+3)
  w + r*(b+a+w^2+28*w+1)

def lookupFee : Overhead :=
  input + tags*(identify tags + input + input^2 + 28*input + 1)

namespace Room

variable (a : Room N Q P w H)
include a

theorem Qle : Q ≤ H := a.wide.trans a.storage

theorem label : innerCount Q ≤ tags H :=
  (innerCount_bounds a.four).2.trans (Nat.mul_le_mul_left _ a.Qle)

theorem spectrum : maxColors Q ≤ colors H :=
  (maxColors_bounds a.four).2.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left a.Qle _))

theorem seeds : Fintype.card (SeedWires N Q P) ≤ seed H := by
  rw [seed_card]
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left (2*Q) a.samples)).trans
    ((Seed.inner_seedLength a.four a.log).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left a.Qle _)))

theorem digits : (commonField N Q).digits ≤ seed H := by
  have he := Seed.inner_seedLength a.four a.log
  have h₀ : 0 < 2*Q*(Q+1) := by have := a.four; positivity
  exact (Nat.le_mul_of_pos_left _ h₀).trans
    (he.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left a.Qle _)))

theorem keyBits : Fintype.card (Internal N Q P) ≤ volumeKey H := by
  rw [bus_card]
  exact Nat.add_le_add_right (Nat.add_le_add a.seeds a.label) _

theorem heads : Fintype.card (Header w) ≤ header H := by
  simp only [Header,Fintype.card_sum,Fintype.card_prod,Fintype.card_unit,Fintype.card_fin]
  exact Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left
    (Nat.mul_le_mul_left _ a.storage) _) _) _

theorem starts : Fintype.card (Input N Q P w) ≤ start H := by
  rw [Fintype.card_sum]
  exact Nat.add_le_add a.heads a.keyBits

theorem sums : Fintype.card (Fin w ⊕ Fin w) ≤ ledgerBits H := by
  rw [Fintype.card_sum,Fintype.card_fin]
  exact Nat.add_le_add a.storage a.storage

theorem counts : Fintype.card (Counts Q w) ≤ rowsBits H := by
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  exact Nat.mul_le_mul a.spectrum a.storage

theorem tickets : Fintype.card (Ticket N Q P w) ≤ ticketBits H := by
  rw [Fintype.card_sum,Fintype.card_sum (β := Counts Q w ⊕ Counts Q w),
    Fintype.card_sum (α := Counts Q w)]
  exact Nat.add_le_add a.starts (Nat.add_le_add a.sums (Nat.add_le_add a.counts a.counts))

theorem out : Fintype.card (Output Q w) ≤ output H := by
  rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]
  exact Nat.add_le_add a.storage (Nat.add_le_add a.storage
    (Nat.add_le_add a.heads (Nat.succ_le_succ a.label)))

theorem tint_bound : (ControlWord.tint N Q P w).size ≤ tintFee H := by
  refine (tint_size _ _ _ _).trans ?_
  change _ ≤ tintCost (seed H) (2*H*(H+1)) (tags H) H
  have h₁ := a.digits
  have h₂ : 2*Q*P ≤ 2*H*(H+1) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ a.Qle) (a.samples.trans (Nat.succ_le_succ a.Qle))
  have h₃ := a.label
  have h₄ := a.storage
  unfold tintCost probeCost idCost sampleCost Seed.BinaryField.networkCost Seed.BinaryField.siteCost
  gcongr

theorem lookup_bound :
    (ControlWord.lookup (SeedWires N Q P) Q w).size ≤ lookupFee H := by
  refine (lookup_size _ _ _).trans ?_
  change _ ≤ H + tags H*(26*(tags H+1)^2+156*(tags H+1)+21+H+H^2+28*H+1)
  have hw := a.storage
  have hk := a.label
  gcongr

end Room

end CoulombDynamics.Partition.Window.Dispatch.Costs
