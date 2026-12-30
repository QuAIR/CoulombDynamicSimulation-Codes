module

public import CoulombDynamics.Partition.LeafSolver
public import CoulombDynamics.Partition.Padding

/-!
# Resource rates of parallel leaf extraction and solution
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.Window.LeafTransfer

open Execution Workspace Workspace.Routing Workspace.Borrow ColorWord
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 500000

variable {S Q w m g k : ℕ} {M : Type}

def levels (S Q : ℕ) := Transit.rankBits S (S * leafWidth Q)

def plan (S Q : ℕ) : Plan (levels S Q) S Q :=
  Transit.packRows S (S * leafWidth Q) flat flat_injective flat_lt

def stagePrice (a t w L : ℕ) := 2*a + 2*w + 4*(1+L)*t

def price (a t w L d u : ℕ) := 2 * stagePrice a t w L + L*d + u + 4

def rate (S Q w m g u : ℕ) :=
  let d := Fintype.card (Row w m g)
  let t := Transit.cost (levels S Q) (2*w) d
  price (LeafKey.cost w) t w (leafWidth Q) d u

theorem rows (hS : 0 < S) (Q : ℕ) : 2^(levels S Q+1) ≤ S*(4*(1+leafWidth Q)) := by
  exact (Transit.pad_le (show 0 < S+S*leafWidth Q by omega)).trans_eq (by ring)

theorem key_bounds (Q S w : ℕ) :
    (Parallel.clean (LeafKey.program Q S w)).length ≤ S * (2*LeafKey.cost w + 2*w) ∧
    Fintype.card (Parallel.Work (LeafKey.program Q S w)) ≤ S*(LeafKey.cost w + 2*w) ∧
    RunsIn (Code.compile (Parallel.clean (LeafKey.program Q S w))) (2*LeafKey.cost w+1) :=
  Parallel.clean_bounds (LeafKey.program_rate Q S w)
    (by simp [Block,Fintype.card_prod])

theorem transfer_length (hS : 0 < S) (Q w m g : ℕ) (M : Type) :
    let d := Fintype.card (Row w m g)
    let t := Transit.cost (levels S Q) (2*w) d
    (transfer (plan S Q) w m g M).length ≤
      S * stagePrice (LeafKey.cost w) t w (leafWidth Q) := by
  dsimp only
  rw [transfer,List.length_append,Code.length_onWires,Code.length_onWires,stagePrice,Nat.mul_add]
  refine Nat.add_le_add (key_bounds Q S w).1 ?_
  rw [← Nat.mul_assoc]
  exact (Transit.length ..).trans (Nat.mul_le_mul_right _ (rows hS Q))

theorem space (hS : 0 < S) (Q w m g : ℕ) (M : Type) [Fintype M] :
    Fintype.card (Scratch (levels S Q) S Q w m g M) ≤ S * rate S Q w m g (Fintype.card M) := by
  let d := Fintype.card (Row w m g)
  let t := Transit.cost (levels S Q) (2*w) d
  have ht : Fintype.card (Exchange.Wires (levels S Q) (2*w) (Row w m g)) ≤
      S * (4*(1+leafWidth Q)*t) := by
    rw [← Nat.mul_assoc]
    exact (Transit.scratch ..).trans (Nat.mul_le_mul_right _ (rows hS Q))
  have hk := (key_bounds Q S w).2.1
  change Fintype.card (Keys S w ⊕ Windows S Q w m g ⊕ (Fin S × M) ⊕
    Parallel.Work (LeafKey.program Q S w) ⊕ Exchange.Wires _ _ _) ≤
    S * price (LeafKey.cost w) t w (leafWidth Q) d (Fintype.card M)
  have hw : Fintype.card (Windows S Q w m g) = S*(leafWidth Q*d) := by
    simp only [Windows,Slots,Fintype.card_prod,Fintype.card_fin,Nat.mul_assoc]
    rfl
  have hx : Fintype.card (Keys S w) = S*(2*w) := by simp [Keys,Block,Fintype.card_prod]
  rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_sum,Fintype.card_sum,hx,hw,
    Fintype.card_prod (Fin S) M,Fintype.card_fin]
  apply (Nat.add_le_add_left (Nat.add_le_add_left
    (Nat.add_le_add_left (Nat.add_le_add hk ht) _) _) _).trans
  unfold price stagePrice
  nlinarith

variable {u : ℕ} {q : Program (LeafBus Q w m g ⊕ M)}

theorem length (hS : 0 < S) (hq : q.length ≤ u) :
    (solve (plan S Q) q).length ≤ S * rate S Q w m g u := by
  have hb : (Bank.array (applyAt (levels S Q) S q)).length ≤ S * u := by
    simpa only [Fintype.card_fin] using Bank.length (applyAt (levels S Q) S q) (d := u)
      (fun i => by simpa only [applyAt,Program.length_onWires] using hq)
  have ht := transfer_length hS Q w m g M
  dsimp only at ht
  simp only [solve,List.length_append,Program.length_inverse,Code.length_compile]
  refine (Nat.add_le_add (Nat.add_le_add ht hb) ht).trans ?_
  unfold rate price
  dsimp only
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_add,Nat.mul_left_comm S 2]
  omega

variable [DecidableEq M]

theorem depth (S : ℕ) (hq : q.length ≤ u) :
    RunsIn (solve (plan S Q) q) (rate S Q w m g u) := by
  let r := levels S Q
  let d := Fintype.card (Row w m g)
  let t := Transit.cost r (2*w) d
  let a := LeafKey.cost w
  have hs : RunsIn (Code.compile (transfer (plan S Q) w m g M)) (2*a+1+t) := by
    rw [transfer,Code.compile_append,Code.compile_onWires,Code.compile_onWires]
    exact ((key_bounds Q S w).2.2.map _).serial ((Instances.runs (Transit.depth (plan S Q) flat (2*w) (Row w m g))).map _)
  have hb : RunsIn (Bank.array (applyAt r S q)) u := by
    exact Bank.depth (fun i => localBank (k := r) i) (fun _ => q)
      (fun _ => (RunsIn.sequential _).weaken hq) apart
  refine ((hs.serial hb).serial hs.inverse).weaken ?_
  change 2*a+1+t+u+(2*a+1+t) ≤ price a t w (leafWidth Q) d u
  rw [price,stagePrice]
  have he : t ≤ 4*(1+leafWidth Q)*t := Nat.le_mul_of_pos_left _ (by positivity)
  omega

end CoulombDynamics.Partition.Window.LeafTransfer
