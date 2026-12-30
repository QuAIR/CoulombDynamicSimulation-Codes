# Quantum simulation of many-electron Coulomb dynamics

Lean formalization of the finite plane-wave problem in *Near-cubic quantum
simulation of many-electron Coulomb dynamics*. The common target includes
spin, hard momentum boundaries, fixed external charges and a reference
system.

**Review checkpoint.** This revision exposes the two main theorems,
Corollary 10 and the comparison of output schedules. The topic files and
four client tests have passed an incremental Lean check. The clean Lake
build, independent proof review, worst-case time between emitted gates and
final documentation are still in progress.

## Start here

Use Lean 4.37.0 with the locked dependencies, including
[Lean-QuantumAlg 3.5.2](https://github.com/QudeLeap/Lean-QuantumAlg/tree/3.5.2)
and Mathlib v4.37.0. Run these commands from the repository root.

```sh
lake build
lake env lean Tests/Public.lean
lake env lean Tests/Finite.lean
lake env lean Tests/Recovery.lean
lake env lean Tests/Boundary.lean
```

The single client import exposes all results. Start with the declarations
below and follow their definitions in [Endpoints](CoulombDynamics/Endpoints).

```lean
import Results
open CoulombDynamics

#check FinalTime.fullTable
#check FinalTime.antisymmetricPairs
#check FinalTime.fermions
#check FinalTime.directScan
#check Returns.upper
#check Returns.lowerPerInterval
#check Returns.matching
#check Returns.irregular
#check Returns.clusteredComparison
#check Returns.unboundedComparison
```

## Reading the statements

Write `L = min(n, m/ℓ)` for electron count `n`, cutoff `m` and box side
`ℓ`. The bounds below suppress fixed powers of the logarithmic precision
parameter, and of the logarithm of the output count for multiple returns.

* [Theorem 1](CoulombDynamics/Endpoints/FinalTime.lean) (`thm:main`).
  Full-table simulation takes order `n + T n² L` gates and order `n`
  work qubits. Antisymmetry within a linear number of specified disjoint
  pairs suffices to reduce workspace to polylogarithmic size at the same
  gate order. This includes fermionic inputs. Direct scanning on arbitrary
  labelled inputs takes order `n² + T n³ L` gates and polylogarithmic
  workspace. The joint error includes the phase, all scratch and any
  reference.
* [Theorem 2](CoulombDynamics/Endpoints/Returns.lean) (`thm:cuts`).
  One circuit must return the state to the original registers at all
  prescribed cuts, in either picture. The upper bound is of order
  `n(K + T n L)`. In the detection range, any admissible circuit uses
  at least `n/4` gates in each interval, even if work remains entangled.
  The lower bound uses half the trace norm on the data. It is specific to
  the return requirement.
* [Corollary 10](CoulombDynamics/Endpoints/Returns.lean) (`cor:irregular`).
  The lower bound depends on the effective number of intervals. Uniform
  and clustered schedules can have the same output count and different
  gate exponents. [An unbounded family](CoulombDynamics/Endpoints/Unbounded.lean)
  supplies instances for arbitrarily large electron counts.

## Proof map

| Manuscript | Topic | Directory |
|---|---|---|
| `eq:H`, `eq:task` | Finite Hamiltonian, symmetries, encoding and physical semantics | Model, Execution |
| `lem:path`, `sec:leaf` | Energy windows, path normalization, local products and direct scanning | Frame, Leaf |
| `lem:color`, `lem:stable`, `lem:capacity` | Color extrapolation and coherent recovery with bounded capacity | Partition |
| `thm:tree` | Recursive short steps for the record layout used here | Partition |
| `sec:radix`, `sec:routing` | Borrowing, routing, source access and arithmetic | Workspace |
| `sec:precision`, `thm:main` | Finite sample requests, elementary rotations and program construction | Uniform, Endpoints |
| `f-lem:conditional`, `f-cor:response`, `eq:signed` | Slater determinants and a detectable one-record signal | Fermion |
| `eq:untouched`, `thm:cuts`, `cor:irregular` | Marginal tests and upper and lower bounds at specified cuts | Returns, Endpoints |

The independent molecular applications (`cor:whole`), binary redundancy
compression, extra gate-set synthesis, mesh routing, numerical tables and
standalone appendix optimizations are outside this formalization.
