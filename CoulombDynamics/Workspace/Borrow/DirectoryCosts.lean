module

public import CoulombDynamics.Workspace.Borrow.MarkedLines
public import CoulombDynamics.Leaf.TagResources

/-!
# One account for the two in-place input directories

The caller supplies the flagged line list and the coarse-charge column.
Both preprocessing costs include restoration and are paid once. A source
request is a single indexed read. Repeated reads, including rereads of a
row during reverse traversal, count separately. The local stream and
rotation scripts have their own costs.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Borrow.Listing.InPlace

open Execution Model CoulombDynamics.FinalTime
open CoulombDynamics.Frame (ScalarSample)
open Lookup.ReadCursor

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 800000

variable {n k C s Q b : ℕ} {D A : Type} {P : Parameters} {T : ℝ}

def directoryFactor (C : ℕ) : ℕ := 9 + perSource*C

def directoryPrice (C : ℕ) : Overhead :=
  Overhead.const (directoryFactor C + perGate) +
    Overhead.const perRead * (Overhead.input + 1) +
    Overhead.const words * (Overhead.input + 1)

theorem directoryPrice_eq (C Q : ℕ) :
    directoryPrice C Q = directoryFactor C + perGate + perRead*(Q+1) + words*(Q+1) := rfl

theorem source_setup (hs : s ≤ C*n) :
    Overlay.setupTime s + Overlay.resetTime s ≤ perSource*C*n := by
  have hi : Overlay.setupTime s + Overlay.resetTime s ≤ perSource*s := by
    rw [perSource,Nat.add_mul]
    exact Nat.add_le_add (Overlay.costs_in_place s 0).1 (Overlay.reset_cost s)
  rw [Nat.mul_assoc perSource]
  exact hi.trans (Nat.mul_le_mul_left _ hs)

/-- A single reserve covers both the forward and reverse passes. -/
theorem directory_setup (e : Pairing n k) (hs : s ≤ C*n) :
    probes k (raw e) + (Overlay.setupTime s + Overlay.resetTime s) ≤ directoryFactor C*n := by
  rw [directoryFactor,Nat.add_mul]
  exact Nat.add_le_add (probes_le e) (source_setup hs)

theorem directory_rates (C Q : ℕ) :
    directoryFactor C ≤ directoryPrice C Q ∧ perGate ≤ directoryPrice C Q ∧
      perRead*(Q+1) ≤ directoryPrice C Q ∧ words*(Q+1) ≤ directoryPrice C Q := by
  rw [directoryPrice_eq]
  have h : directoryFactor C + perGate ≤
      directoryFactor C + perGate + perRead*(Q+1) + words*(Q+1) :=
    (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  exact ⟨(Nat.le_add_right _ _).trans h,(Nat.le_add_left _ _).trans h,
    (Nat.le_add_left _ _).trans (Nat.le_add_right _ _),Nat.le_add_left _ _⟩

theorem directory_query (C Q : ℕ) : probeCost Q ≤ directoryPrice C Q := by
  apply le_trans _ (directory_rates C Q).2.2.1
  rw [probeCost,show perRead = Leaf.Direct.accessFactor + 6 from rfl,Nat.add_mul]
  exact Nat.add_le_add (Leaf.Direct.index_cost 0 Q).2.2.1 (by omega)

theorem directory_units (C Q : ℕ) :
    (∀ a : Gate (Wires n D A), portTime a ≤ directoryPrice C Q) ∧
    probeCost Q ≤ directoryPrice C Q ∧
    memory Q ≤ words*(Q+1) ∧ memory Q ≤ directoryPrice C Q := by
  obtain ⟨_,hg,_,hw⟩ := directory_rates C Q
  exact ⟨fun a => (time_per_gate a).trans hg,directory_query C Q,
    memory_le Q,(memory_le Q).trans hw⟩

/-- There is no positivity assumption on the number of sources or requests. -/
theorem traffic_polynomial (e : Pairing n k) (p : Program (Wires n D A))
    (hs : s ≤ C*n) (Q requests : ℕ) :
    trafficCost e p s Q requests ≤ (n+p.length+requests) * directoryPrice C Q := by
  obtain ⟨hd,hg,hr,_⟩ := directory_rates C Q
  have h : 9*n + perSource*s ≤ n*directoryPrice C Q := by
    apply le_trans _ (Nat.mul_le_mul_left n hd)
    rw [Nat.mul_comm n,directoryFactor,Nat.add_mul,Nat.mul_assoc perSource]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hs) _
  rw [Nat.add_mul,Nat.add_mul]
  exact (traffic_le_total e p s Q requests).trans
    (Nat.add_le_add (Nat.add_le_add h (Nat.mul_le_mul_left _ hg)) (Nat.mul_le_mul_left _ hr))

/-- An upper bound in requests can include a fixed polynomial amount of
replay per visit. The source lookup uses the same precision as the cursor. -/
theorem traffic_replay (e : Pairing n k) (p : Program (Wires n D A))
    (hs : s ≤ C*n) (u : Overhead) {visits requests : ℕ}
    (hr : requests ≤ visits * u Q) :
    trafficCost e p s Q requests ≤
      (n+p.length+visits) * ((1+u)*directoryPrice C) Q := by
  apply (traffic_polynomial e p hs Q requests).trans
  rw [Overhead.times_eval,← Nat.mul_assoc]
  apply Nat.mul_le_mul_right
  change n + p.length + requests ≤ (n+p.length+visits) * (1+u Q)
  rw [Nat.mul_add,Nat.mul_one]
  have ht := hr.trans (Nat.mul_le_mul_right (u Q) (Nat.le_add_left visits (n+p.length)))
  exact Nat.add_le_add (Nat.le_add_right _ _) ht

/-- The traffic charge of the line translator is the same on both sides
of the relabeling, including every repeated occurrence of a gate. -/
theorem traffic_relabel (e : Pairing n k) (p : Program (Wires n D A))
    (x : LineOrder e) (s Q requests : ℕ) :
    trafficCost e (mapProgram k x.labels p) s Q requests = trafficCost e p s Q requests := by
  have he : (portTime (n:=n) (D:=D) (A:=A)) ∘ (mapGate k x.labels) = portTime := rfl
  rw [trafficCost,trafficCost,mapProgram,List.map_map,he]

/-- The input arrays are excluded from the bound on the separate
working registers. No second source or line table is charged. -/
structure DirectoryCharge (C Q : ℕ) (e : Pairing n k) (p : Program (Wires n D A))
    (s : ℕ) : Prop where
  sweeps : probes k (raw e) + (Overlay.setupTime s + Overlay.resetTime s) ≤ directoryFactor C*n
  gate : ∀ a : Gate (Wires n D A), portTime a ≤ directoryPrice C Q
  query : probeCost Q ≤ directoryPrice C Q
  scratch : memory Q ≤ words*(Q+1)
  storage : memory Q ≤ directoryPrice C Q
  total : ∀ requests, trafficCost e p s Q requests ≤ (n+p.length+requests)*directoryPrice C Q

theorem directory_charge (e : Pairing n k) (p : Program (Wires n D A))
    (hs : s ≤ C*n) (Q : ℕ) : DirectoryCharge C Q e p s := by
  obtain ⟨hg,hr,hw,hm⟩ := directory_units (n:=n) (D:=D) (A:=A) C Q
  exact ⟨directory_setup e hs,hg,hr,hw,hm,traffic_polynomial e p hs Q⟩

/-- All three layouts use the same completed source bank. The inequalities
along the two sweeps refer to the original cells, including their spare bit. -/
structure SourceDirectory (v : ScalarSample P T b) (n Q : ℕ)
    (z : Overlay.Bank P.sources) : Prop where
  restore : Overlay.reset Q z = Overlay.raw v
  charge : ∀ i, (Overlay.lookup Q z i : ℤ) = v.coarse.code i
  count : Leaf.Direct.rowCount n z = v.records n
  setupBits : ∀ t ≤ P.sources, ∀ i,
    ((Overlay.scan Q)^[t] (0,Overlay.raw v)).2 i ≤ 2^Q
  resetBits : ∀ t ≤ P.sources, ∀ i, ((Overlay.reverseStep Q)^[t] (0,z)).2 i ≤ 2^Q
  replica : ∀ u (i : Fin (Fintype.card v.Replica)),
    Lookup.StaticSource.sourceAt v Q u z i.val = Leaf.Source.src v u ((Uniform.replicaOrder v).symm i)
  single : ∀ u i, Lookup.StaticSource.single v n Q u z i =
    Partition.Window.metadata (Leaf.Source.src v u) (some ((Uniform.labelOrder v n).symm i))
  packed : ∀ u i, original (consecutive n v.Replica) (Leaf.Source.src v u)
    (catalog n (Uniform.replicaOrder v)) i = Lookup.StaticSource.packed v n Q u z i
  search : ∀ (i : Fin (Leaf.Direct.rowCount n z)) j, j ≤ Q →
    let t := Lookup.ReadCursor.address P.sources Q (Overlay.column z) (i.val-n-1) j
    t ≤ P.sources ∧ Overlay.column z t ≤ 2^Q

theorem source_directory (v : ScalarSample P T b) (hN : 2*v.records n ≤ 2^Q)
    (z : Overlay.Bank P.sources) (hz : z = Overlay.slots v Q) :
    SourceDirectory v n Q z := by
  subst z
  exact ⟨Overlay.restored v hN,Overlay.charge_code v hN,Leaf.Direct.rowCount_eq rfl hN,
    fun t ht => (Leaf.Direct.ready hN t ht).2.2.1,
    fun t ht => (Leaf.Direct.ready hN t ht).2.2.2,
    Lookup.StaticSource.sourceAt_eq v hN,Lookup.StaticSource.single_eq v hN,
    Lookup.StaticSource.packed_eq v hN,Leaf.Direct.source_reads _ rfl hN⟩

def sourceScratch (Q : ℕ) :=
  Overlay.setupStorage Q + Overlay.accessStorage Q +
    Uniform.Machine.storage Overlay.recover Q + 3*(Q+1)

/-- The labelled and fully alternating branches need only the source bank.
They require no dummy list of record addresses. -/
theorem source_only (v : ScalarSample P T b) (hp : P.Admissible n C)
    (hN : 2*v.records n ≤ 2^Q) (z : Overlay.Bank P.sources) (hz : z = Overlay.slots v Q) :
    SourceDirectory v n Q z ∧
    Overlay.setupTime P.sources + Overlay.resetTime P.sources ≤ perSource*C*n ∧
    sourceScratch Q ≤ words*(Q+1) ∧ sourceScratch Q ≤ directoryPrice C Q ∧
    probeCost Q ≤ directoryPrice C Q ∧
    ∀ requests : ℕ, Overlay.setupTime P.sources + Overlay.resetTime P.sources +
      requests * probeCost Q ≤ (n+requests) * directoryPrice C Q := by
  have hw : sourceScratch Q ≤ words*(Q+1) := by
    apply le_trans _ (memory_le Q)
    unfold sourceScratch memory
    exact Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.add_le_add_right (Nat.le_add_left _ _) _) _) _
  obtain ⟨hd,_,_,hs⟩ := directory_rates C Q
  have hu : perSource*C ≤ directoryPrice C Q :=
    (Nat.le_add_left (perSource*C) 9).trans hd
  refine ⟨source_directory v hN z hz,source_setup hp.1,hw,hw.trans hs,directory_query C Q,?_⟩
  intro requests
  rw [Nat.add_mul,Nat.mul_comm n]
  exact Nat.add_le_add ((source_setup hp.1).trans (Nat.mul_le_mul_right n hu))
    (Nat.mul_le_mul_left _ (directory_query C Q))

variable {m g w d l r : ℕ} {ε G : ℝ}

/-- The supplied tables are the ones read by the marked decoder and by
the metadata lookups. The bound counts the length of the delivered word. -/
theorem directory_marked (e : Pairing n k) (v : ScalarSample P T b)
    (hp : P.Admissible n C) (hn : n ≤ 2^Q) (hN : 2*v.records n ≤ 2^Q)
    (y : MarkedBuilt (Paired (donors n k (pairing_bound e))) (lab P T : Op n m g) ε w G d l r)
    (a : Table n) (ha : a = completeTable k (raw e))
    (z : Overlay.Bank P.sources) (hz : z = Overlay.slots v Q) :
    let x := fromTable e a ha
    let q := marked_pairs e hn y
    (restored k a).line = raw e ∧
    SourceDirectory v n Q z ∧
    Listing.read (pairing_bound e) x.labels = e ∧
    (∀ B rev j, q.port.ask B rev j = (y.port.ask B rev j).map (Tagged.map (x.address hn))) ∧
    q.labelled.tags.map Tagged.gate = mapProgram k x.labels y.base.p ∧
    q.base.p.length = y.base.p.length ∧
    (∀ requests, trafficCost e q.base.p P.sources Q requests =
      trafficCost e y.base.p P.sources Q requests) ∧
    DirectoryCharge C Q e q.base.p P.sources := by
  intro x q
  obtain ⟨ha₀,_,_,_,hq⟩ := marked_setup (e:=e) hn y a ha
  have he : q.base.p = mapProgram k x.labels y.base.p := by
    change mapProgram k (supplied e).labels y.base.p = _
    unfold x
    rw [supplied_eq,fromTable_eq]
  refine ⟨ha₀,source_directory v hN z hz,x.read_eq,hq,q.labelled.decode.trans he,
    ?_,?_,directory_charge e q.base.p hp.1 Q⟩
  · rw [he,Listing.length]
  intro requests
  rw [he]
  exact traffic_relabel e y.base.p x _ _ _

end CoulombDynamics.Workspace.Borrow.Listing.InPlace
