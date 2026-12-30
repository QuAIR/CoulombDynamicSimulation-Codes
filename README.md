# Quantum simulation of many-electron Coulomb dynamics

Lean proofs for the finite plane-wave model in *Near-cubic quantum simulation
of many-electron Coulomb dynamics*. The two tasks have different correctness
conditions. **Theorem 1** approximates the state at a single final time,
including its phase and all work qubits. **Theorem 2** asks for intermediate
outputs on the original electron registers. Its gate lower bound uses that
extra requirement. **Corollary 10** allows unequal time intervals.

## Build and inspect

Install [Elan](https://github.com/leanprover/elan) and Git. From the repository
root, use the checked-in toolchain and Lake manifest. The first build
requires access to public dependencies. Later builds reuse the Lake cache.
The versions are
Lean 4.37.0, [Mathlib v4.37.0](https://github.com/leanprover-community/mathlib4/tree/b19a33db3379b26e9dd8e640ee93c4f0548fca0a)
and [Lean-QuantumAlg 3.5.2](https://github.com/QudeLeap/Lean-QuantumAlg/tree/0ba5afae06907ee2cdda0f16b340c6902b071df1).

Build the library with one command.

```sh
lake build
```

To check the examples, run any of the following tests after the build.
Each test imports only `Results`.

```sh
lake env lean Tests/Public.lean
lake env lean Tests/Finite.lean
lake env lean Tests/Recovery.lean
lake env lean Tests/Boundary.lean
```

[Results.lean](Results.lean) is the sole client entry point. Place this
example in a Lean file in the package. All names below are relative to
`CoulombDynamics`. Each linked name leads to its defining module.

```lean
import Results
open CoulombDynamics

#check FinalTime.simulations
#check FinalTime.prepared
#check Returns.prepared
#check FinalTime.shared
#check Returns.shared
#check Returns.upper
#check Returns.lowerPerInterval
#check Returns.matchingWord
#check Returns.irregularWord
#check Returns.clusteredComparison
#print axioms FinalTime.simulations
#print axioms Returns.matchingWord
```

## Model and notation

Fix the spin multiplicity `g ≥ 1` and a natural constant `C`. There are
`n ≥ 1` electrons, cutoff `m ≥ 1` and side length `ℓ ≥ 1`. Each record
contains a momentum in the integer cube `[−m,m]³` and a spin. There are
`M = (2m+1)³` spatial modes. Both the number of positive external sources
and their total charge are bounded by `Cn`. Coincident locations are
permitted. See [`Model.Parameters.Admissible`](CoulombDynamics/Model/Lattice.lean).

* `Λ = m/ℓ`, `L = min(n,Λ)` and `J = max(4, ⌈log₂(4 + nM(1+T)/ε)⌉)`.
  [`Model.budgetLog_eq`](CoulombDynamics/Model/Precision.lean) relates the integer implementation to the real formula.
  [`Execution.Overhead`](CoulombDynamics/Execution/Resources.lean) is a polynomial expression with natural coefficients.
  These polynomials are chosen **before** the sizes, physical instance,
  times, error and input state. Some internal statements use the letter
  `L` for a precision index.
* One gate acts on one or two qubits with unrestricted connectivity.
  Inverses, controls, routing, loading classical data and uncomputation
  all contribute to the word length. The input state is supplied.
  Workspace counts qubits in addition to the data.
* The physical Hamiltonian uses truncated shifts. Transfers exclude the
  zero mode and reach at most `2m` per coordinate. The lab picture is
  `exp(−itH)` and the interaction picture is `exp(itA) exp(−itH)`.
  [`Returns.Fourier.physical_eq`](CoulombDynamics/Endpoints/PhysicalReturns.lean) identifies the matrix with the Fourier sum,
  including the nuclear phases and sign.

## Theorem 1 · One final time

For `T ≥ 0` and `0 < ε < 1/2`, [`FinalTime.simulations`](CoulombDynamics/Endpoints/Simulation.lean) states all four
guarantees together. The table suppresses fixed polynomial factors in `J`.
Each branch links to its stronger construction statement.

| Input promise and construction | Gate bound | Extra qubits |
|---|---|---|
| Arbitrary valid labels, [`FinalTime.fullTable`](CoulombDynamics/Endpoints/FinalTime.lean) | `n + T n² L` | `n · poly(J)` |
| Antisymmetry in specified pairs, [`FinalTime.antisymmetricPairs`](CoulombDynamics/Endpoints/FinalTime.lean) | `n + T n² L` | `poly(J)` |
| Fermionic input, [`FinalTime.fermions`](CoulombDynamics/Endpoints/FinalTime.lean) | `n + T n² L` | `poly(J)` |
| Arbitrary valid labels, [`FinalTime.directScan`](CoulombDynamics/Endpoints/FinalTime.lean) | `n² + T n³ L` | `poly(J)` |

In the pair case the caller supplies `k` disjoint pairs and a fixed
density bound `n ≤ c k`. The fully antisymmetric case chooses pairs
internally. Small instances can use the scan construction.

[`FinalTime.Simulation`](CoulombDynamics/Endpoints/Simulation.lean) supplies a finite list of rotation instructions.
[`FinalTime.Performs`](CoulombDynamics/Endpoints/Simulation.lean) compares the output of the decoded gate sequence with
zero work and the **phase-sensitive** evolved state. It quantifies over
an arbitrary reference index and a normalized summable family in the
input sector. The error norm includes every output wire, even components
outside the legal encoding. The conclusion also holds after a separate
allowed perturbation at each gate. [`FinalTime.FiniteProgram`](CoulombDynamics/Endpoints/Builder/Encoded.lean) retains the
construction and cost traces. The full-table parallel schedule has depth
bounded by `(1 + T n L) · poly(J) · exp(O(log(2n)/log J))`, with the
explicit factor in [`FinalTime.depthFactor`](CoulombDynamics/Endpoints/Depth.lean).

## Theorem 2 · Prescribed returns

Fix one picture and one unitary program before choosing the fermionic
input. Its prefixes must be correct at all `K ≥ 1` cuts, with no fresh input,
reset or measurement. The lower-bound test uses half the trace norm on
the original records. Work may remain entangled. The upper construction
satisfies a joint vector bound at every cut.

| Result | Conditions and conclusion |
|---|---|
| [`Returns.upper`](CoulombDynamics/Endpoints/Returns.lean) | For `h > 0`, `T = Kh` and `0 < ε < 1/2`, the gate bound is `n(K + T n L)` times a fixed polynomial in `J + ⌈log₂ K⌉`. Workspace is polynomial in the same argument. |
| [`Returns.lowerPerInterval`](CoulombDynamics/Endpoints/Lower.lean) | For `n₀ ≤ n`, `2n ≤ gM`, `0 ≤ ε ≤ ε₀` and `h_det ≤ h ≤ cℓ/n`, every segment costs at least `n/4` gates, for any finite workspace and any common per-record basis injection. |
| [`Returns.matching`](CoulombDynamics/Endpoints/Returns.lean) and [`Returns.matchingWord`](CoulombDynamics/Endpoints/Realized.lean) | When also `h ≤ h_alg` and `ε > 0`, the optimum lies between `nK/4` and `nK · poly(J + ⌈log₂ K⌉)`. The second result compares it directly with the emitted word and allows gatewise edits. |

Here [`Model.detection`](CoulombDynamics/Model/Scales.lean) is `h_det = max(n^(−7/6)/Λ, n^(−8/3))` and
[`Model.algorithm`](CoulombDynamics/Model/Scales.lean) is `h_alg = 1/(nL)`. [`Returns.lowerRange_exists`](CoulombDynamics/Endpoints/Lower.lean)
chooses positive `c`, `ε₀` and a size threshold depending only on `g,C`.
It proves `0 < h_det ≤ h_alg ≤ cℓ/(2n)` in the stated size range.
[`Returns.RunSpec.attainable`](CoulombDynamics/Returns/Realized.lean) proves membership and attainment before using
the minimum. The optimum fixes the binary data encoding and allows
arbitrary finite work. [`Returns.EveryCut`](CoulombDynamics/Returns/Streaming/EveryCut.lean) allows enlargement of the
workspace and arbitrary references. [`Returns.one_source_nonempty`](CoulombDynamics/Endpoints/ReturnExamples.lean)
supplies actual normalized inputs for an unbounded family with a unit source.

## Corollary 10 · Unequal gaps

For positive gaps `hⱼ` summing to `T`, set
`K_eff = Σⱼ min(1,hⱼ/h_det)`. [`Returns.irregularUpper`](CoulombDynamics/Endpoints/Returns.lean) gives the same
upper formula for any positive list. Under the preceding size and small
error conditions with each `hⱼ ≤ cℓ/(2n)`, [`Returns.irregularLower`](CoulombDynamics/Endpoints/Lower.lean)
gives the lower bound `n(K_eff − 1)/8`. See [`Returns.irregular`](CoulombDynamics/Endpoints/Returns.lean) for the
two-sided estimate and [`Returns.irregularWord`](CoulombDynamics/Endpoints/Realized.lean) for a particular emitted
word. [`Returns.RunSpec.at_prefix`](CoulombDynamics/Returns/Realized.lean) measures its prefixes at the exact
partial sums.

The example in [`Returns.clusteredComparison`](CoulombDynamics/Endpoints/Returns.lean) has `s ≥ 2`, `n = s⁶`,
`m = s¹¹`, `ℓ = s²`, `T = 1`, and `K = s¹⁵`. It applies for sufficiently
large `s` at each sufficiently small fixed positive error.

| Schedule | Optimum up to logarithmic factors |
|---|---|
| Uniform gaps of length `s⁻¹⁵` | `s²¹ = n^(7/2)` |
| `s³` cuts per period of length `s⁻¹²`, concentrated in its last `s⁻³⁰` units | `s¹⁸ = n³` |

The uniform schedule has effective count `s¹⁵`. For the clustered one
the count lies between `s¹²` and `s¹²(1 + s⁻¹⁴)`. See
[`Returns.Example.effective_uniform_example`](CoulombDynamics/Returns/ExampleSpeed.lean) and [`Returns.Example.effective_blocks`](CoulombDynamics/Returns/ExampleSpeed.lean).
The error within a cluster is bounded by a model constant divided by
`s⁶` in [`Returns.Example.span_error`](CoulombDynamics/Returns/ExampleSpeed.lean), independently of the period number.

[`Returns.Example.Benchmark`](CoulombDynamics/Returns/Benchmark.lean) compares both optima. [`Returns.Example.Separated`](CoulombDynamics/Returns/Streaming/Benchmark.lean)
ensures distinct physical cut positions for the clustered construction.
[`Returns.unboundedComparison`](CoulombDynamics/Endpoints/Unbounded.lean) supplies arbitrarily large admissible
instances, even with zero source allowance. [`Returns.onlineComparison`](CoulombDynamics/Endpoints/OnlineComparison.lean)
also bounds the work of the two serial controllers.
[`Returns.preparedComparison`](CoulombDynamics/Endpoints/PreparedComparison.lean) adds both input passes. In particular,
[`Uniform.Clock.Cluster.Serviced`](CoulombDynamics/Uniform/Stream/ClusterPass.lean) keeps all `s¹⁵` physical cut positions
while using `s¹²` as the period count in the cost formula.

## How the circuits are generated

[`FinalTime.Maker.generators`](CoulombDynamics/Endpoints/Maker/Generators.lean) builds the four families from the tagged leaf
circuits. Scalar inputs follow the manuscript's promise. A query returns a
signed dyadic approximation at the requested precision in polynomial work
and bits. [`Uniform.Supply`](CoulombDynamics/Uniform/Input.lean) includes the capped box length, time, charges
and fractional coordinates. [`Uniform.terminating`](CoulombDynamics/Uniform/Read.lean) and [`Uniform.readIndex_spec`](CoulombDynamics/Uniform/Read.lean)
bound the tolerance scan and the chosen precision index. The latter is
between `J` and `J+3`. The floor construction [`Uniform.witness`](CoulombDynamics/Uniform/Input.lean) proves
existence. Callers can provide other valid answers, including ties.

* **Startup.** [`Uniform.Startup.configure`](CoulombDynamics/Uniform/Startup/Boot.lean) and [`Uniform.Startup.configureCuts`](CoulombDynamics/Uniform/Startup/Observed.lean)
  exhibit the first accepted reading and the stopping flags of the
  compiled integer loops. These recover both precision indices. [`Uniform.Startup.bank_size`](CoulombDynamics/Uniform/Startup/Widths.lean)
  sizes the arithmetic from binary input lengths and the stop index.
  [`Uniform.Startup.Produces`](CoulombDynamics/Uniform/Startup/Observed.lean) ties the indices used for each prepared
  circuit to those flags. [`Uniform.Startup.Ratio.outputs`](CoulombDynamics/Uniform/Startup/Ratio.lean) covers signed
  time conversion and integer ceiling division.
* **Finite rotations.** [`FinalTime.operationBits_eq`](CoulombDynamics/Endpoints/GateBits.lean) gives a linear bit
  bound. [`FinalTime.Maker.Circuit.sound`](CoulombDynamics/Endpoints/Maker/Delivery.lean) proves the error bound after
  rendering and a further local perturbation. The ideal real-valued
  operators specify the target. Many proof definitions are noncomputable.
  The deliverable is a formal circuit construction, without a standalone
  simulator or hardware backend.
* **Classical control.** [`FinalTime.Maker.Circuit.integer_control`](CoulombDynamics/Endpoints/Maker/Metered.lean) and
  [`FinalTime.Maker.Circuit.integer_work`](CoulombDynamics/Endpoints/Maker/Metered.lean) describe the integer cursor, its
  stopping rule and its work. [`FinalTime.online`](CoulombDynamics/Endpoints/Online.lean) emits one physical gate
  per visit after setup. An idle visit emits a zero-angle gate. The
  parallel depth estimate belongs to the unpadded full-table circuit.
* **Input passes.** [`FinalTime.prepared`](CoulombDynamics/Endpoints/Prepared.lean) includes setup and restoration
  in all four serial words. [`FinalTime.Maker.Prepared`](CoulombDynamics/Endpoints/Maker/InputPass.lean) allocates two
  linear passes even if the core is empty. [`Returns.prepared`](CoulombDynamics/Endpoints/PreparedReturns.lean) includes
  those passes just once per schedule, before the first cut and within
  the last cut. Each extra pulse can itself be perturbed. The error and
  gate bounds include those pulses. The serial depth is at most the gate
  count. Halving the internal tolerance increases the precision index by
  at most one per halving.
* **Access model.** [`Uniform.Stream.Cursor.dispatch`](CoulombDynamics/Uniform/Stream/Packed.lean) counts visited nodes,
  indexed child requests and scanned positions in bounded local words.
  [`Uniform.Meter.Bound`](CoulombDynamics/Uniform/Stream/VisitCost.lean) gives a charge for each gate and every prefix,
  allowing a fixed polynomial surcharge per access. The charge includes
  the integer rotation scripts on a hit. See
  [`FinalTime.Maker.Circuit.metered`](CoulombDynamics/Endpoints/Maker/VisitFees.lean) and [`Uniform.Clock.Board.fees_cover`](CoulombDynamics/Uniform/Stream/ClockFees.lean).
  Selecting a child by index and applying a local label map are interface
  operations. Their internal cost is accounted for separately where a
  reader is implemented below. These bounds do not measure Lean evaluation
  time or compile arbitrary functions to a machine model.
* **Source data.** A writable coarse-charge field per source holds a
  reversible prefix index. [`Workspace.Borrow.Listing.InPlace.source_only`](CoulombDynamics/Workspace/Borrow/DirectoryCosts.lean)
  covers its use and restoration. The separate storage bound excludes
  the input arrays. Repeated lookups count separately.
  [`Leaf.Direct.index_cost`](CoulombDynamics/Leaf/TagResources.lean) and [`Leaf.archived_leaves`](CoulombDynamics/Leaf/Archive.lean) cover the indexed
  leaf reader and its labelled instructions. The circuits require no
  quantum memory oracle.
* **Specified pairs.** [`FinalTime.Maker.pairGenerator`](CoulombDynamics/Endpoints/Maker/Generators.lean) uses an input table
  of `n` flagged rows. The first `2k` hold the supplied endpoints and the
  rest start empty. [`Workspace.Borrow.Listing.InPlace.marked_setup`](CoulombDynamics/Workspace/Borrow/MarkedLines.lean)
  bounds the passes by `9n` probes and proves restoration.
  [`Workspace.Borrow.Listing.InPlace.directory_marked`](CoulombDynamics/Workspace/Borrow/DirectoryCosts.lean) combines the pair
  and source tables.
* **Read-only alternative.** [`FinalTime.listed`](CoulombDynamics/Endpoints/Listed.lean) accepts all record numbers
  in a read-only list with the pairs first. The remaining numbers may be
  in any order. [`FinalTime.Maker.templateGenerator`](CoulombDynamics/Endpoints/Maker/Generators.lean) chooses one circuit
  before the labels. [`FinalTime.ReadOnly`](CoulombDynamics/Endpoints/Listed.lean) and
  [`Workspace.Borrow.Listing.marked_ask`](CoulombDynamics/Workspace/Borrow/MarkedLines.lean) identify its data ports in either
  direction. Relabeling uses at most two forward reads per gate, with
  explicit charges in [`Workspace.Borrow.Listing.time_per_gate`](CoulombDynamics/Workspace/Borrow/LineAccess.lean) and
  [`Workspace.Borrow.Listing.space_per_gate`](CoulombDynamics/Workspace/Borrow/LineAccess.lean).
* **Fixed labels.** [`FinalTime.Maker.fermionGenerator`](CoulombDynamics/Endpoints/Maker/Generators.lean) uses the fixed
  donor wires through [`FinalTime.Maker.original`](CoulombDynamics/Endpoints/Maker/Sectors.lean) and needs no pair
  table. This also applies at every prescribed return.
  [`FinalTime.Maker.fullGenerator`](CoulombDynamics/Endpoints/Maker/Generators.lean) and [`FinalTime.Maker.scanGenerator`](CoulombDynamics/Endpoints/Maker/Generators.lean)
  also build their circuits independently of pair data.
* **Timed outputs.** [`Returns.online`](CoulombDynamics/Endpoints/Online.lean) accepts gap queries. [`Returns.absolute`](CoulombDynamics/Endpoints/Online.lean)
  accepts absolute times at two precisions, with two guard bits each.
  [`Uniform.Clock.AbsoluteReadout.stamped`](CoulombDynamics/Uniform/Stream/Stamped.lean) accounts for differencing the
  two signed readings, keeping only the preceding pair between packets.
  [`Uniform.Clock.Stamp.available`](CoulombDynamics/Uniform/Stream/Stamp.lean) gives valid readings for every schedule.
  [`Uniform.Clock.Stamp.take`](CoulombDynamics/Uniform/Stream/Stamp.lean) proves independence of the unread suffix.
  [`Uniform.Clock.Board.timestamps`](CoulombDynamics/Uniform/Stream/Absolute.lean) allows independently rounded readings,
  even if equal gaps yield different integers. [`Uniform.Clock.Board.Prepared`](CoulombDynamics/Uniform/Stream/ReturnPass.lean)
  gives the final word and its cut positions after input passes.

### What the integer readings determine

The following refinement makes the order of choices explicit. In
[`Uniform.Reading.observe`](CoulombDynamics/Endpoints/SharedReturns.lean) the first accepted precision gives an index
`L` in `[J,J+3]`. [`Uniform.Reading.capture`](CoulombDynamics/Uniform/Reading/Fields.lean) keeps the capped box length,
duration and each source row at [`Uniform.Reading.digits`](CoulombDynamics/Uniform/Reading/Fields.lean), a precision
linear in `C+L`. The rows are indexed input data. They can be read
again as needed. [`Uniform.Reading.Matches`](CoulombDynamics/Uniform/Reading/Accuracy.lean) describes every physical
interpretation of these integers, including different real side lengths
above the cap.

* [`FinalTime.shared`](CoulombDynamics/Endpoints/SharedFinal.lean) fixes each of the four serial circuits using these
  integers. In [`FinalTime.SharedWord`](CoulombDynamics/Endpoints/SharedWord.lean) the emitter is chosen before the
  compatible real parameters, their error tolerance and the gate edits.
* [`Returns.shared`](CoulombDynamics/Endpoints/SharedReturns.lean) fixes one provider before the choice of schedule,
  picture and physical interpretation. The controller in
  [`Returns.CommonReadout`](CoulombDynamics/Endpoints/SharedBoard.lean) takes absolute timestamps. For a given picture
  and the same timestamps, [`Uniform.Clock.Board.same_words`](CoulombDynamics/Uniform/Reading/BeforeCuts.lean) proves equality
  of the emitted prefix at **every** cut, even for different real gaps.

Both constructions run on the dyadic representative [`Uniform.Reading.model`](CoulombDynamics/Uniform/Reading/Fields.lean).
[`Uniform.Reading.Reader.all_queries`](CoulombDynamics/Uniform/Reading/Answers.lean) implements its scalar queries by a
fixed integer register program with space linear in the input and query
precisions. [`Uniform.Reading.physical_close`](CoulombDynamics/Uniform/Reading/Energy.lean) compares the Hamiltonians.
[`Uniform.Reading.Matches.finalTime`](CoulombDynamics/Uniform/Reading/Accuracy.lean) and [`Uniform.Reading.Matches.cut`](CoulombDynamics/Uniform/Reading/Accuracy.lean) bound
the remaining propagator errors. [`Uniform.Reading.Matches.finalCost`](CoulombDynamics/Uniform/Reading/Counts.lean) and
[`Uniform.Reading.Matches.returnCost`](CoulombDynamics/Uniform/Reading/Counts.lean) absorb the change in cutoff by
doubling the gate coefficient. This refinement uses the same classical
access model as above.

The numerical part of each descent and return uses the fixed register
program [`Uniform.Navigation.program`](CoulombDynamics/Uniform/Stream/Navigation.lean). [`Uniform.Navigation.visit_safe`](CoulombDynamics/Uniform/Stream/Visit.lean) and
[`Uniform.Navigation.access`](CoulombDynamics/Uniform/Stream/Service.lean) identify the output of [`Uniform.Navigation.visit`](CoulombDynamics/Uniform/Stream/Navigation.lean)
with the labelled stream request. [`Uniform.Navigation.bill`](CoulombDynamics/Uniform/Stream/Service.lean) covers the
instructions in the per-access charge. [`FinalTime.Maker.Circuit.arithmetic`](CoulombDynamics/Endpoints/Maker/Arithmetic.lean)
and [`Uniform.Navigation.on_returns`](CoulombDynamics/Uniform/Stream/ServiceCost.lean) bound the live numerical stack for the
two actual emitters, including visits that emit an idle pulse.

## Proof map

Use the TeX labels to locate results across revisions. The line numbers
refer to the manuscript used for these proofs. Each link opens the module
that defines the declaration. The package builds without the manuscript.

### Hamiltonian, gates and execution

| Manuscript | Lean declarations | What the proof checks |
|---|---|---|
| `sec:use`, `eq:H` · 445–459 | [`Model.shift_kills_exit`](CoulombDynamics/Model/Translation.lean), [`Model.shift_star`](CoulombDynamics/Model/Translation.lean), [`Model.H_hermitian`](CoulombDynamics/Model/Physics.lean), [`Returns.Fourier.transfer_eq`](CoulombDynamics/Endpoints/PhysicalReturns.lean) | Hard boundaries, adjoints, Hermiticity and the two opposite shifts. |
| `eq:H`, `thm:cuts` · 450–456, 500 | [`Model.hamiltonian`](CoulombDynamics/Model/QuantumAlg.lean), [`Model.lab_eq_timeEvolution`](CoulombDynamics/Model/QuantumAlg.lean), [`Model.interaction_eq_timeEvolution`](CoulombDynamics/Model/QuantumAlg.lean), [`Model.step_interaction`](CoulombDynamics/Model/Picture.lean) | Both propagators use the same finite Hamiltonian in Lean-QuantumAlg. |
| Symmetry · 445–459, 1050–1057 | [`Model.permOp_H`](CoulombDynamics/Model/Exchange.lean), [`Model.target_alternating`](CoulombDynamics/Model/Picture.lean), [`Model.pullback_alternating`](CoulombDynamics/Model/Picture.lean) | Permuting complete records commutes with the Hamiltonian. The target and its inverse preserve the fermionic sector. |
| `eq:task` · 461–473 | [`Execution.Gate`](CoulombDynamics/Execution/Gate.lean), [`Execution.Clean.reference`](CoulombDynamics/Execution/Clean.lean), [`Execution.Native.named_solves`](CoulombDynamics/Execution/Native.lean), [`Execution.Clean.certified`](CoulombDynamics/Execution/Certified.lean) | The physical word has a native owned execution and a resource bound. Its exact matrix is the native target. Approximation to the physical propagator is proved separately on valid input with zero work. |
| Native budgets · 478–485, 499–523 | [`Execution.Native.Completion`](CoulombDynamics/Execution/Limits.lean), [`FinalTime.Performs.owned`](CoulombDynamics/Endpoints/Owned.lean), [`Returns.RunSpec.owned`](CoulombDynamics/Endpoints/Owned.lean) | One unitary completion for all promised inputs and references. The owned execution meets the stated gate bound rounded down, including at every cut. |
| Native instructions · 461–473, 499–523 | [`Execution.Native.instruction`](CoulombDynamics/Execution/NativeWord.lean), [`Execution.Native.ordered`](CoulombDynamics/Execution/NativeWord.lean), [`Execution.Native.reflects`](CoulombDynamics/Execution/NativeWord.lean), [`Execution.Native.ordered_prefix`](CoulombDynamics/Execution/NativeWord.lean) | Lean-QuantumAlg's native word retains every unitary token and argument order. Equality of native words implies equality of the original physical gate lists. |
| Native execution · 478–485, 499–523 | [`FinalTime.Performs.nativeTrace`](CoulombDynamics/Endpoints/NativeTrace.lean), [`Returns.RunSpec.nativeTrace`](CoulombDynamics/Endpoints/NativeTrace.lean) | The same gate allowance and joint approximation hold for the native execution. Each return uses exactly the corresponding prefix of the entire native word. |

### Construction for Theorem 1

| Manuscript | Lean declarations | What the proof checks |
|---|---|---|
| `sec:window` · 530–557 | [`Frame.pair_window`](CoulombDynamics/Frame/Kinematics.lean), [`Frame.source_window`](CoulombDynamics/Frame/Kinematics.lean), [`Frame.Addresses.unique`](CoulombDynamics/Frame/Address.lean), [`Frame.window_mass`](CoulombDynamics/Frame/Packing.lean) | Half-integral centers, shell enumeration, inverse addresses and padding. |
| `eq:chain`, `eq:tel` · 559–588 | [`Frame.closed_boundary`](CoulombDynamics/Frame/Gap.lean), [`Frame.telescope`](CoulombDynamics/Frame/Gap.lean), [`Frame.remainder_formula`](CoulombDynamics/Frame/Remainder.lean), [`Frame.frame_propagator_bound`](CoulombDynamics/Frame/Tail.lean) | Equality goes to the low band. The coupling expansion stops at its first crossing, retaining the exact residual orbit. |
| Lemma 3, `lem:path` · 600–644 | [`Frame.TableLaw.support_size`](CoulombDynamics/Frame/Grouping.lean), [`Leaf.Channel.matching_preparations`](CoulombDynamics/Leaf/PathPrepare.lean), [`Leaf.inverse_blocks`](CoulombDynamics/Leaf/FirstCrossing.lean), [`Leaf.central_blocks`](CoulombDynamics/Leaf/FirstCrossing.lean), [`Leaf.first_crossing`](CoulombDynamics/Leaf/FirstCrossing.lean) | Connected support, forward and reverse amplitudes, phases and the crossing term. |
| `lem:path`, `sec:leaf` · 600–671 | [`Leaf.FixedBlocks.local_blocks`](CoulombDynamics/Leaf/FirstCrossing.lean), [`Leaf.FixedBlocks.binary_blocks`](CoulombDynamics/Leaf/FirstCrossing.lean), [`Leaf.crossing_wires`](CoulombDynamics/Leaf/FirstCrossing.lean), [`Frame.duration_bound`](CoulombDynamics/Frame/Schedule.lean) | Local unitary compressions and wire bounds. Only retained paths enter the gate compiler. The discarded paths bound the remainder. |
| `sec:leaf`, `appendix:counter` · 673–682, 1659–1666 | [`Leaf.Grid.wordSum_succ`](CoulombDynamics/Leaf/Sorting.lean), [`Leaf.Grid.segment_error`](CoulombDynamics/Leaf/Segment.lean), [`Leaf.Counter.compressed_block`](CoulombDynamics/Leaf/Counter.lean), [`Leaf.Grid.segment_clean`](CoulombDynamics/Leaf/Recovery.lean) | Sorted grid products with repetition, truncation and signal reuse. |
| Window leaf · 673–682 | [`Leaf.Query.report_clean`](CoulombDynamics/Leaf/ReportClean.lean), [`Leaf.labelWindowFactory`](CoulombDynamics/Leaf/LabelWindow.lean) | Checked weighted partial permutations implement the retained terms on a local register. |
| Direct scans · 673–682, 1014–1023 | [`Leaf.labelScanWithBank`](CoulombDynamics/Leaf/LabelScan.lean), [`Leaf.Direct.Guide.clean`](CoulombDynamics/Leaf/DirectClean.lean), [`Leaf.Query.staged_clean`](CoulombDynamics/Leaf/StagedClean.lean), [`Leaf.Query.tickets_clean`](CoulombDynamics/Leaf/Addressed.lean), [`Leaf.LabelScanResult.request_cost`](CoulombDynamics/Leaf/TagResources.lean) | The scan reuses the same addressed query at every clock value. The error bound includes all work qubits. The cost includes each traversal of the data and source labels. |
| Lemma 4, `lem:color`, `appendix:counting` · 708–769, 1716–1722 | [`Partition.ColorWord.moment_eq_flows`](CoulombDynamics/Partition/Flow.lean), [`Partition.ColorWord.unordered_bound`](CoulombDynamics/Partition/Unordered.lean), [`Partition.ColorWord.color_extrapolation`](CoulombDynamics/Partition/ColorTheorem.lean) | Local uniformity of order `2qP`, cancellation and extrapolation error at most `4 · 16^(−q)`. |
| `appendix:couple` · 1675–1686 | [`Partition.Seed.comparison`](CoulombDynamics/Partition/Coupling.lean), [`Partition.Seed.BinaryField.site_circuit`](CoulombDynamics/Partition/SeedCircuit.lean), [`Uniform.Field.table_resources`](CoulombDynamics/Uniform/Stream/FieldTable.lean) | Comparison with the exact color law, polynomial seeds and arithmetic for the binary field. |
| Color evaluation · 1675–1686 | [`Uniform.Field.Selection.both`](CoulombDynamics/Uniform/Stream/FieldSelect.lean), [`Uniform.Field.emitted_color`](CoulombDynamics/Uniform/Stream/FieldAccess.lean), [`Uniform.Field.measured_inner`](CoulombDynamics/Uniform/Stream/FieldAccess.lean), [`Uniform.Field.measured_outer`](CoulombDynamics/Uniform/Stream/FieldAccess.lean), [`Workspace.Borrow.ColorMeter.request_J`](CoulombDynamics/Workspace/Borrow/ColorMeter.lean) | Finite multiplication masks, evaluation, uncomputation and the same selected child in a borrowed window. |
| Addressing · 849–918, 1035 | [`Partition.Window.Driver.LocalLabels.charged_le`](CoulombDynamics/Partition/MarkedCharge.lean), [`Partition.Window.Driver.LocalLabels.Uncached.all_requests`](CoulombDynamics/Uniform/Stream/FieldAccess.lean), [`Workspace.Borrow.ColorMeter.embedded`](CoulombDynamics/Workspace/Borrow/ColorMeter.lean) | [`Workspace.Borrow.MarkedChild.reindex_port`](CoulombDynamics/Workspace/Borrow/MarkedDrive.lean) preserves each reply under a change of width expression. [`Workspace.Borrow.ColorMeter.Charged`](CoulombDynamics/Workspace/Borrow/ColorMeter.lean) allows rebuilding the color tables at each selected width computation. |
| Lemmas 5–6, `lem:stable`, `lem:capacity` · 780–843 | [`Partition.threeCalls_block`](CoulombDynamics/Partition/Recovery.lean), [`Partition.clean_recovery`](CoulombDynamics/Partition/Activation.lean), [`Partition.inverse_effect`](CoulombDynamics/Partition/Effects.lean), [`Partition.last_effect`](CoulombDynamics/Partition/Effects.lean), [`Partition.simultaneous_recovery_reference`](CoulombDynamics/Partition/Capacity.lean) | The cubic recovery map, activation effects and overflow on entangled inputs. |
| Theorem 7, `thm:tree` · 849–918 | [`Partition.Window.marked_solver`](CoulombDynamics/Partition/MarkedSolver.lean), [`Partition.Window.long_tree`](CoulombDynamics/Partition/LongTree.lean), [`Partition.Window.long_fraction`](CoulombDynamics/Partition/LongFraction.lean) | Short and long schedules in the record layout used here, including inverse depth. The abstract theorem takes a bounded local solver and a table with up to two dynamic payloads per slot. The Coulomb application constructs the solver and uses the finer step of [`FinalTime.tree_short`](CoulombDynamics/Endpoints/TreeParameters.lean). |
| `appendix:tiles`, `appendix:permutation` · 1688–1708 | [`Partition.Tile.pass_lt`](CoulombDynamics/Partition/Tiles.lean), [`Partition.LeafSpan.parallel_disjoint`](CoulombDynamics/Partition/Tiles.lean), [`Partition.scanCharge_le`](CoulombDynamics/Partition/Tiles.lean), [`Partition.Window.LeafTransfer.solve`](CoulombDynamics/Partition/LeafSolver.lean) | Unequal lengths and parallel padded banks at candidate starts. |
| `sec:radix`, `sec:routing` · 924–982 | [`Workspace.Borrow.borrow_clean`](CoulombDynamics/Workspace/Borrow/Donor.lean), [`Workspace.Borrow.Packing.table_bound`](CoulombDynamics/Workspace/Borrow/Grouped.lean), [`Workspace.Borrow.Packing.branch_respects`](CoulombDynamics/Workspace/Borrow/Outer.lean), [`Workspace.Borrow.top_clean`](CoulombDynamics/Workspace/Borrow/Top.lean) | Extracting and restoring an antisymmetric bit, keeping same-pair singleton terms and preserving the promise across color calls. |
| `sec:precision` · 985–1015 | [`Frame.ScalarSample.rounding_error_le`](CoulombDynamics/Frame/Rounding.lean), [`Frame.ScalarSample.frame_error`](CoulombDynamics/Frame/Budget.lean), [`FinalTime.Maker.physical`](CoulombDynamics/Endpoints/Maker/Physical.lean), [`FinalTime.cumulative_error`](CoulombDynamics/Endpoints/GateBits.lean) | One rounded Hamiltonian for all tests and phases. Rounding, frame truncation, simulation and local gate errors fit the joint budget. |
| `thm:main`, `eq:gate-factors` · 478–495, 1017–1036 | [`FinalTime.Maker.fromAnswers`](CoulombDynamics/Endpoints/Maker/Input.lean), [`FinalTime.Full.realizePlan`](CoulombDynamics/Endpoints/Maker/Table.lean), [`FinalTime.Maker.scanCalls`](CoulombDynamics/Endpoints/Maker/Scan.lean), [`FinalTime.Maker.pairs`](CoulombDynamics/Endpoints/Maker/Sectors.lean), [`FinalTime.Maker.fermions`](CoulombDynamics/Endpoints/Maker/Sectors.lean) | Finite stopping, the two cutoff regimes, zero time, a vanishing rounded inverse box length and the small-size fallback. |

### Prescribed returns and their lower bound

| Manuscript | Lean declarations | What the proof checks |
|---|---|---|
| `thm:cuts`, `eq:phasecost` · 500–523, 1218–1225 | [`Returns.Fourier.original_iff`](CoulombDynamics/Endpoints/PhysicalReturns.lean), [`Returns.Fourier.cut_bounds`](CoulombDynamics/Endpoints/PhysicalReturns.lean), [`Returns.Streaming.FiniteProgram.every_cut`](CoulombDynamics/Returns/Streaming/EveryCut.lean) | Original data wires, the explicit Hamiltonian and one fixed word for all requested times in either picture. |
| `eq:sample`, `eq:untouched` · 1071–1101 | [`Execution.Program.card_untouched`](CoulombDynamics/Execution/Registers.lean), [`Returns.sample_mean`](CoulombDynamics/Returns/Sample.lean), [`Returns.sample_square`](CoulombDynamics/Returns/Moments.lean), [`Returns.interval_untouched`](CoulombDynamics/Returns/Probe.lean) | Unchanged joint marginal on untouched records and a second-moment distinguishability estimate. |
| Lemma 8, `f-lem:conditional` · 1105–1151 | [`Fermion.OrthonormalList.slater_unit`](CoulombDynamics/Fermion/Slater.lean), [`Fermion.OrthonormalList.slater_variance`](CoulombDynamics/Fermion/Variance.lean), [`Fermion.OrthonormalList.condition_slater`](CoulombDynamics/Fermion/ConditionalDensity.lean), [`Fermion.IsFrame.two_record`](CoulombDynamics/Fermion/TwoRecord.lean) | Normalization, single substitutions and the occupied subspace after conditioning on one electron. |
| `f-eq:hs`, `f-eq:one` · 1114–1151 | [`Fermion.phase_frame_coeff`](CoulombDynamics/Fermion/Grid.lean), [`Fermion.isFrame_positionFrame`](CoulombDynamics/Fermion/Grid.lean), [`Fermion.pair_frame`](CoulombDynamics/Fermion/Kernel.lean) | An exact finite frame on a grid of `4m+1` points per axis with spin. The frequency range prevents aliasing. |
| Corollary 9, `f-cor:response` · 1152–1171 | [`Fermion.depleted_growth`](CoulombDynamics/Fermion/Growth.lean), [`Fermion.PacketProjector.quadratic_response`](CoulombDynamics/Fermion/Quadratic.lean), [`Fermion.PacketProjector.observable_change`](CoulombDynamics/Fermion/Quadratic.lean) | The needed specialization to narrow occupied and testing orbitals. The proof uses the finite frame above and a quadratic remainder bound. |
| `f-eq:direct`, `appendix:packets` · 1175–1206, 1972–1985 | [`Fermion.sizes_exist`](CoulombDynamics/Fermion/Size.lean), [`Fermion.width_exists`](CoulombDynamics/Fermion/Width.lean), [`Fermion.direct_sum_lower`](CoulombDynamics/Fermion/Direct.lean), [`Fermion.exchange_absolute`](CoulombDynamics/Endpoints/PhysicalReturns.lean), [`Fermion.Packing.favorable_center`](CoulombDynamics/Fermion/Average.lean) | Active and spectator orbitals fit. The direct term dominates exchange. Averaging over `2W` translations cancels the first-order source contribution. |
| `eq:signed`, `eq:two-clocks` · 501–504, 1208–1218 | [`Fermion.physical_witness`](CoulombDynamics/Fermion/Witness.lean), [`Returns.signal_iff`](CoulombDynamics/Returns/Clocks.lean), [`Returns.detection_ratio`](CoulombDynamics/Returns/Consequences/Clocks.lean), [`Returns.Response.accurate_interval`](CoulombDynamics/Returns/Consequences/Sharp.lean) | A signal for each time offset and picture. The witness may change with the interval. The actual program remains fixed. |
| `cor:irregular`, `sec:spacing` · 1231–1252 | [`Returns.Floor.pending`](CoulombDynamics/Returns/Charging.lean), [`Returns.Floor.irregular`](CoulombDynamics/Returns/Charging.lean), [`Uniform.Clock.paced_clustered_by_le`](CoulombDynamics/Uniform/Stream/PacedClustered.lean) | Greedy disjoint groups, the unfinished tail and a clustered circuit that only propagates the period-end error. |
| Consequences · 522, 1093–1101 | [`Returns.algorithm_example`](CoulombDynamics/Endpoints/ReturnExamples.lean), [`Returns.short_example`](CoulombDynamics/Endpoints/ReturnExamples.lean), [`Returns.sparse_example`](CoulombDynamics/Endpoints/ReturnExamples.lean) | Algorithmic spacing, short gaps and sparse schedules. |

## Tests and scope

[Public](Tests/Public.lean) includes a controlled phase, native execution,
the ordered native word, an argument swap that preserves the matrix,
independent signed time readings and a work-bit flip with zero marginal
error and joint error `√2`. [Finite](Tests/Finite.lean) checks small
Slater and pair examples, color moments, repeated times and effective
counts, the signed startup ratio, the stopping threshold, and the two
passes for a single cut or an empty core. It also checks signed coordinate
wraparound and a common circuit for every sufficiently large box.
[Recovery](Tests/Recovery.lean) checks three-call recovery on
a concrete unitary. [Boundary](Tests/Boundary.lean) checks the edge of
the cube, zero mode, source phase, a threshold tie and axis selection.

The proof map distinguishes general statements from the versions needed
for the finite Hamiltonian. In particular the local solver premise of the
abstract partition theorem is discharged in the end-to-end construction.
The response proof uses the packet specialization described above.
The repository makes no optimality claim for a single final state.

Outside this development are the continuum and ground-state applications
of Corollary 11 (`cor:whole`, lines 1254–1329), which require continuum
error, initialization and energy-estimation results. Also outside scope
are the binary redundancy extension for arbitrary labels (`sec:radix`,
lines 965–967), extra gate-set synthesis and mesh routing, the separate
spin-model application, comparisons and numerical tables in Section 7,
and independent appendix optimizations such as Proposition 12
(`prop:nodes`). The finite tests exercise the main proof. They do not
certify the manuscript's floating-point tables.
