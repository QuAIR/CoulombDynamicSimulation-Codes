module

public import CoulombDynamics.Endpoints.Maker.Arithmetic
public import CoulombDynamics.Endpoints.Maker.Generators

/-!
# A read-only order for the prescribed antisymmetric pairs
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.FinalTime

open Model Execution CoulombDynamics.Frame CoulombDynamics.Uniform

open Maker Maker.Circuit Fermion Workspace.Borrow Workspace.Borrow.Listing

variable {n m g C k L : ℕ} {P : Parameters} {T ε : ℝ}

/-- A single canonical loop, chosen before any of the paired labels,
serves every order. Only its data ports depend on the list. The
remaining labels after the first two per pair may be in any order. -/
def ReadOnly (hi : Instance P n m C T ε) (r : Overhead) (hfit : 2*k ≤ n)
    (hL : budgetLog n m T ε ≤ L) (hn : n ≤ 2^L)
    (z : Low (Paired (donors n k hfit) (α:=Record m g)) P T ε (r L)) : Prop :=
  let p := z.base.p
  let c := Machine.factor Turn.code
  (∀ a ∈ p, portTime a ≤ 2*(c+1)) ∧
  (p.map portTime).sum ≤ p.length * (2*(c+1)) ∧
  portSpace L ≤ (c+2)*(L+1) ∧
  ∀ e : Pairing n k, Nonempty (LineOrder e) ∧ ∀ x : LineOrder e,
    let y := marked_for x hn z
    let u := Low.circuit r L (S:=Paired e) (p:=P) (T:=T) (ε:=ε) y
    let q := Rotation.run (pacedTape u hi hL)
    let G := Mode.borrowed.scans n * gateBound (Walk.price r r L) n m P T
    y.base.p = mapProgram k x.labels p ∧ y.base.p.length = p.length ∧
    (∀ B rev j, y.port.ask B rev j =
      (z.port.ask B rev j).map (Tagged.map (x.address hn))) ∧
    Online u hi hL ∧ Arithmetic u hi hL ∧
    Delivered (Paired e) (lab P T) ε G ⌊G⌋₊ q ∧
    ∀ q', Execution.Pointwise (unitError (pacedBits r L)) q q' →
      Delivered (Paired e) (lab P T) ε G ⌊G⌋₊ q'

theorem read_ports (hi : Instance P n m C T ε) (r : Overhead) (hfit : 2*k ≤ n)
    (hL : budgetLog n m T ε ≤ L) (hn : n ≤ 2^L)
    (z : Low (Paired (donors n k hfit) (α:=Record m g)) P T ε (r L)) :
    ReadOnly hi r hfit hL hn z := by
  unfold ReadOnly
  intro p c
  refine ⟨fun a _ => time_per_gate a,time_total p,space_per_gate L,?_⟩
  intro e
  refine ⟨LineOrder.cover e,?_⟩
  intro x y u q G
  exact ⟨built_for_program x z.base,Workspace.Borrow.Listing.length _ _ _,
    marked_ask x hn z,online u hi hL,arithmetic u hi hL,paced_sound u hi hL⟩

/-- Supply the complete order read-only, or use the in-place prefix
completion. No extra list of positions is requested by this theorem. -/
theorem listed (hg : 1 ≤ g) (C c : ℕ) :
    ∃ r : Overhead, ∀ {n m : ℕ} {P : Parameters} {T ε : ℝ} (hi : Instance P n m C T ε)
      (s : Supply P T) (e : ∀ i, DyadicSample i ε),
    ∃ j, Stop (fun i => (e i).code) j ∧ j ≤ budgetLog n m T ε+3 ∧
      let L := readIndex n m s e j
      L ≤ budgetLog n m T ε+3 ∧
      ∃ (hL : budgetLog n m T ε ≤ L) (hn : n ≤ 2^L),
      ∀ k, n ≤ c*k → ∀ hfit : 2*k ≤ n,
      ∃ z : Low (Paired (donors n k hfit) (α:=Record m g)) P T ε (r L),
        ReadOnly hi r hfit hL hn z := by
  obtain ⟨r,⟨f⟩⟩ := templateGenerator hg C c
  refine ⟨r,?_⟩
  intro n m P T ε hi s e
  obtain ⟨j,hj,hj'⟩ := terminating e hi.electrons hi.cutoff hi.time hi.accuracy hi.le_one
  obtain ⟨hl,hu⟩ := readIndex_spec n m hi.time hi.accuracy s e hj
  have hn : n ≤ 2^readIndex n m s e j := by
    have hw : n ≤ 2^budgetLog n m T ε := by exact_mod_cast hi.scale.1
    exact hw.trans (Nat.pow_le_pow_right (by decide) hl)
  exact ⟨j,hj,hj',hu,hl,hn,fun k hk hfit =>
    ⟨f hi s e j hj k hk hfit,read_ports hi r hfit hl hn _⟩⟩

end CoulombDynamics.FinalTime
