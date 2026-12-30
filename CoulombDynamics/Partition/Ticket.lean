module

public import CoulombDynamics.Partition.Census

/-!
# Collected routing data at a physical row
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.Window.Dispatch

open Workspace Workspace.Network Workspace.Routing Execution ColorWord ControlWord Natural Parallel
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 640000

variable {n m g N Q P S R w k : ℕ} {J V σ : Type}

abbrev Ticket (N Q P w : ℕ) :=
  Input N Q P w ⊕ (Fin w ⊕ Fin w) ⊕ Counts Q w ⊕ Counts Q w

def source (N Q P w : ℕ) : Network (Ticket N Q P w) (Input N Q P w) :=
  Network.route Sum.inl

def upperWord (N Q P w : ℕ) : WordNet (Ticket N Q P w) w :=
  Network.route (fun i => .inr (.inl (.inl i)))

def volume (N Q P w : ℕ) : WordNet (Ticket N Q P w) w :=
  Network.route (fun i => .inr (.inl (.inr i)))

def rankWord (N Q P w : ℕ) (t : Hue Q) : WordNet (Ticket N Q P w) w :=
  Network.route (fun i => .inr (.inr (.inl (t,i))))

def population (N Q P w : ℕ) (t : Hue Q) : WordNet (Ticket N Q P w) w :=
  Network.route (fun i => .inr (.inr (.inr (t,i))))

def ticket [NeZero S] (N Q P w : ℕ) (hn : S ≤ 2^k) :
    Network (Block S (Input N Q P w)) (Block S (Ticket N Q P w)) :=
  zip (keep S (Input N Q P w)) (zip (ledger N Q P w hn)
    (zip (ranks N Q P w hn) (census N Q P w hn)))

def desk [NeZero S] (N Q P w : ℕ) (hn : S ≤ 2^k) :=
  (distributed N Q P w hn).thenNet (ticket N Q P w hn)

variable (hn : S ≤ 2^k) (A : Layout N S J V) (D : System n m g N w σ V) (z : A.Names Q P)

theorem desk_header [NeZero S] (x : Bits (Block S (Input N Q P w))) (i : Fin S) :
    (headerPort N Q P w).run ((source N Q P w).run (get ((desk N Q P w hn).run x) i)) =
      (headerPort N Q P w).run (get x i) := distributed_header hn x i

variable [NeZero Q] [Fintype J] (h : Widths N Q w) (j : J) (q : Fin (A.len j))

structure Ready (y : Bits (Ticket N Q P w)) : Prop where
  entry : (source N Q P w).run y = cardAt A D z j q
  upper : (upperWord N Q P w).run y = digits w (A.cells.base (A.bill z) j + A.bill z j)
  sum : (volume N Q P w).run y = digits w (∑ k, A.bill z k)
  count : (A.span j).internal N Q → ∀ hg : genuine (A.atGroup z j), ∀ c,
    (population N Q P w (hueAt h.four _ hg c)).run y = digits w (Load.count (A.colors z D j) c)
  rank : (A.span j).internal N Q → ∀ (hg : genuine (A.atGroup z j)) (hu : q.val < (A.span j).count),
    let c := A.colors z D j ⟨q.val,hu⟩
    (rankWord N Q P w (hueAt h.four _ hg c)).run y =
      digits w (Bucket.preceding (A.colors z D j) c ⟨q.val,hu⟩ + 1)

theorem ticket_ready [NeZero S] {x : Bits (Block S (Input N Q P w))}
    (hx : Labeled A D z x) :
    Ready A D z h j q (get ((ticket N Q P w hn).run x) (A.cells.atRow j q)) := by
  have hl := ledger_at hn A D z hx h.capacity h.leaves j q
  constructor
  · exact hx.row j q
  · exact congrArg (fun a => a ∘ Sum.inl) hl
  · exact congrArg (fun a => a ∘ Sum.inr) hl
  · exact fun hj hg => census_count hn A D z hx h j hj hg q
  exact fun hj hg => ranks_used hn A D z hx h j hj hg q

theorem desk_ready [NeZero S] :
    Ready A D z h j q (get ((desk N Q P w hn).run (A.given D z)) (A.cells.atRow j q)) :=
  ticket_ready hn A D z h j q (distributed_labeled hn A D z h.capacity)

end CoulombDynamics.Partition.Window.Dispatch
