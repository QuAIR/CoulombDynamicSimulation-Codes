module

public import CoulombDynamics.Partition.MemoryScale
public import CoulombDynamics.Partition.LocalExtent

/-!
# Reducing network dimensions to a one-row calculation

The one-row schematic keeps the parameter registers and all prefix
rounds of the desired instance. Only its outer row count is changed.
-/

@[expose] public section
noncomputable section

namespace CoulombDynamics.Partition.Window

open Workspace Workspace.Routing Execution ColorWord ControlWord Parallel
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

variable {S k : ℕ}

theorem head_memory (Q S w : ℕ) :
    Address.extent (Work (Head.roots Q S w)) =
      S * Address.extent (Work (Head.roots Q 1 w)) :=
  (Scales.batch S (Read.root w Q)).work

theorem leaf_scale (Q S w : ℕ) :
    Scales S (LeafKey.program Q S w) (LeafKey.program Q 1 w) :=
  ((Scales.kept S (Header w)).joined
    (Scales.fixed S _ _ (LeafKey.indices S w) (LeafKey.indices 1 w))).applied (LeafKey.pick Q w)

theorem leaf_memory (Q S w : ℕ) :
    Address.extent (Work (LeafKey.program Q S w)) =
      S * Address.extent (Work (LeafKey.program Q 1 w)) :=
  (leaf_scale Q S w).work

namespace Dispatch

theorem one_row (k : ℕ) : 1 ≤ 2^k := Nat.two_pow_pos k

variable [NeZero S] (N Q P w : ℕ)

theorem distributed_scale (h : S ≤ 2^k) :
    Scales S (distributed N Q P w h) (distributed N Q P w (one_row k)) :=
  (Scales.batch S (headerPort N Q P w)).joined
    ((Scales.batch S (beacon N Q P w)).series
      (Scales.ahead (Internal N Q P) h (one_row k)))

theorem ledger_scale (h : S ≤ 2^k) :
    Scales S (ledger N Q P w h) (ledger N Q P w (one_row k)) := by
  have t := (Scales.batch S (charge N Q P w)).series
    (Scales.inclusive_scan (Network.add w) Segment.add_assoc h (one_row k))
  have u := (Scales.batch S (markless w)).series (Scales.behind (Fin w) h (one_row k))
  exact t.joined (t.series u)

theorem rank_scale (h : S ≤ 2^k) :
    Scales S (ranks N Q P w h) (ranks N Q P w (one_row k)) := by
  have x := (Scales.grouped (Network.add w) Segment.add_assoc h (one_row k)).series
    (Scales.inside S (Fin w))
  exact (Scales.batch S (ballots N Q P w)).series (x.transposed (maxColors Q))

theorem census_scale (h : S ≤ 2^k) :
    Scales S (census N Q P w h) (census N Q P w (one_row k)) :=
  ((Scales.batch S ((headerPort N Q P w).thenNet (Read.last w))).joined
    (rank_scale N Q P w h)).series (Scales.behind (Counts Q w) h (one_row k))

theorem ticket_scale (h : S ≤ 2^k) :
    Scales S (ticket N Q P w h) (ticket N Q P w (one_row k)) :=
  (Scales.kept S (Input N Q P w)).joined
    ((ledger_scale N Q P w h).joined
      ((rank_scale N Q P w h).joined (census_scale N Q P w h)))

theorem plan_scale (R : ℕ) (h : S ≤ 2^k) :
    Scales S (plan N Q P w R h) (plan N Q P w R (one_row k)) :=
  ((distributed_scale N Q P w h).series (ticket_scale N Q P w h)).applied (issue N Q P w R)

theorem plan_memory (R : ℕ) (h : S ≤ 2^k) :
    Address.extent (Parallel.Work (plan N Q P w R h)) =
      S * Address.extent (Parallel.Work (plan N Q P w R (one_row k))) :=
  (plan_scale N Q P w R h).work

end Dispatch
end CoulombDynamics.Partition.Window