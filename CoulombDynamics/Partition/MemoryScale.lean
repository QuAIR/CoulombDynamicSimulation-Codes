module

public import CoulombDynamics.Partition.RowOps
public import CoulombDynamics.Partition.Broadcast
public import CoulombDynamics.Execution.Address

/-!
# Exact row scaling of the parallel network memory

At a fixed number of prefix rounds, all the scratch extents are exactly
the row count times those of a one-row instance. The one-row instance
retains the same column count and the same number of prefix rounds.
-/

@[expose] public section
noncomputable section

namespace CoulombDynamics.Partition.Parallel

open Execution Workspace Workspace.Routing
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 640000

variable {n : ℕ} {I O J T A B : Type}
    [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    [Fintype J] [DecidableEq J] [Fintype T] [DecidableEq T]
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

def Scales (n : ℕ) (p : Network I O) (q : Network J T) :=
  Address.extent p.Mem = n * Address.extent q.Mem

namespace Scales

theorem batch (n : ℕ) (p : Network I O) :
    Scales n (rows (Fin n) p) (rows (Fin 1) p) := by
  change n*Address.extent p.Mem = n*(1*Address.extent p.Mem)
  rw [one_mul]

theorem fixed [Address O] [Address T] (n : ℕ) (I J : Type)
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] (x : Bits O) (y : Bits T) :
    Scales n (constants I x) (constants J y) := by
  change 0 = n*0
  rw [Nat.mul_zero]

theorem permuted [Address O] [Address T] (n : ℕ) (e : O ↪ I) (f : T ↪ J) :
    Scales n (permute e) (permute f) := by
  change 0 = n*0
  rw [Nat.mul_zero]

variable [Address A] [Address B]

theorem series {p : Network I (Block n A)} {p₁ : Network J (Block 1 A)}
    {q : Network (Block n A) O} {q₁ : Network (Block 1 A) T}
    (hp : Scales n p p₁) (hq : Scales n q q₁) :
    Scales n (p.thenNet q) (p₁.thenNet q₁) := by
  change n * Address.extent A + (Address.extent p.Mem + Address.extent q.Mem) =
      n * (1 * Address.extent A + (Address.extent p₁.Mem + Address.extent q₁.Mem))
  unfold Scales at hp hq
  rw [hp,hq]
  ring

theorem applied {p : Network I (Block n A)} {p₁ : Network J (Block 1 A)}
    (hp : Scales n p p₁) (q : Network A O) :
    Scales n (applyRows p q) (applyRows p₁ q) :=
  hp.series (batch n q)

theorem joined {p : Network I (Block n A)} {p₁ : Network J (Block 1 A)}
    {q : Network I (Block n B)} {q₁ : Network J (Block 1 B)}
    (hp : Scales n p p₁) (hq : Scales n q q₁) :
    Scales n (zip p q) (zip p₁ q₁) := by
  change n*Address.extent A + n*Address.extent B +
    (Address.extent p.Mem + Address.extent q.Mem + 0) =
    n * (1*Address.extent A + 1*Address.extent B +
      (Address.extent p₁.Mem + Address.extent q₁.Mem + 0))
  unfold Scales at hp hq
  rw [hp,hq]
  ring

theorem transposed {p : Network (Block n A) (Block n B)}
    {p₁ : Network (Block 1 A) (Block 1 B)} (m : ℕ) (hp : Scales n p p₁) :
    Scales n (columns m p) (columns m p₁) := by
  change m*(n*Address.extent B) +
    ((m*(n*Address.extent A) + (0 + m*Address.extent p.Mem)) + 0) =
    n * (m*(1*Address.extent B) +
      ((m*(1*Address.extent A) + (0 + m*Address.extent p₁.Mem)) + 0))
  unfold Scales at hp
  rw [hp]
  ring

theorem kept (n : ℕ) (A : Type) [Fintype A] [DecidableEq A] [Address A] :
    Scales n (keep n A) (keep 1 A) := permuted _ _ _

theorem reversed (n : ℕ) (A : Type) [Fintype A] [DecidableEq A] [Address A] :
    Scales n (reverseRows n A) (reverseRows 1 A) := permuted _ _ _

theorem inside (n : ℕ) (A : Type) [Fintype A] [DecidableEq A] [Address A] :
    Scales n (interior (n:=n) A) (interior (n:=1) A) := permuted _ _ _

variable [NeZero n] {k : ℕ}

theorem inclusive_scan (p : Network (A ⊕ A) A) (ha : Associative p)
    (h : n ≤ 2^k) (h₁ : 1 ≤ 2^k) : Scales n (scan p ha h) (scan p ha h₁) := by
  change (steps k).length * (n*Address.extent A +
    (n*Address.extent A + n*Address.extent (LocalAux p))) =
    n * ((steps k).length * (1*Address.extent A +
      (1*Address.extent A + 1*Address.extent (LocalAux p))))
  ring

theorem grouped (p : Network (A ⊕ A) A) (ha : Associative p)
    (h : n ≤ 2^k) (h₁ : 1 ≤ 2^k) : Scales n (segmented p ha h) (segmented p ha h₁) :=
  inclusive_scan (Segment.operation p) (Segment.operation_assoc p ha) h h₁

theorem ahead (A : Type) [Fintype A] [DecidableEq A] [Address A]
    (h : n ≤ 2^k) (h₁ : 1 ≤ 2^k) : Scales n (forward A h) (forward A h₁) :=
  (grouped (Segment.copy A) Segment.copy_assoc h h₁).series (inside n A)

theorem behind (A : Type) [Fintype A] [DecidableEq A] [Address A]
    (h : n ≤ 2^k) (h₁ : 1 ≤ 2^k) : Scales n (backward A h) (backward A h₁) :=
  ((reversed n (Segment.Marked A)).series (ahead A h h₁)).series (reversed n A)

omit [NeZero n] in
theorem work {p : Network I (Block n A)} {p₁ : Network J (Block 1 A)}
    (hp : Scales n p p₁) :
    Address.extent (Work p) = n * Address.extent (Work p₁) := by
  change n*Address.extent A+Address.extent p.Mem =
    n*(1*Address.extent A+Address.extent p₁.Mem)
  unfold Scales at hp
  rw [hp,one_mul,Nat.mul_add]

end Scales
end CoulombDynamics.Partition.Parallel
