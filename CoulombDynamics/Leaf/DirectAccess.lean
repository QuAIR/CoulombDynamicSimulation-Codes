module

public import CoulombDynamics.Leaf.Direct

/-!
# Arithmetic formulas for the directly cached payload

The direct procedure has no variable interval length or inherited
multiplier. The count is a classical constant, and updates require no
scattering inside the arithmetic engine.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator

open CoulombDynamics.Model CoulombDynamics.Frame
open scoped Classical


open CoulombDynamics.Execution CoulombDynamics.Workspace CoulombDynamics.Leaf.Formula
open CoulombDynamics.Partition CoulombDynamics.Leaf.Rates
set_option synthInstance.maxSize 2048

variable {n m g q b w d s : ℕ} {z : FinalTime.Stage} {p : Parameters} {T : ℝ}
  {r : ScalarSample p T b}



namespace Direct

variable {H R : ℕ} {u δ : ℝ} {h : 0 < r.beta}

structure Instance (z : FinalTime.Stage) (h : 0 < r.beta) (n m g q d s : ℕ)
    (u δ : ℝ) where
  x : Config n m g
  i : Fin (2^d)
  j : Fin (2^s)
  a : Rates.Path z (r.records n) n m q
  y : Config n m g
  reach : (branch (r:=r) x i j a).Moves h u δ y

namespace Instance
variable (v : Instance z h n m g q d s u δ)

abbrev B := branch (r:=r) v.x v.i v.j v.a
abbrev start (R : ℕ) := store r R v.x v.B.request
abbrev finish (R : ℕ) := store r R v.y v.B.request

def access (hr : r.records n ≤ 2^H) (R : ℕ) :
    Branch.Access H R (H+1) 1 (Branch.storeCost H 1+1)
      (fun x : Instance z h n m g q d s u δ => x.B)
      (fun x => x.start R) (fun x => x.finish R) y := by
  constructor
  · intro I E _
    exact NatField.bounded E _ hr
  · intro I E _
    exact NatField.bounded E 1 (show 0 < 2^H by positivity)
  · intro I E hv _
    constructor
    · rintro ⟨j,c⟩
      cases c
      · exact hv.wire (fun c => .inr (j,c))
      · refine (Bus.constant E 0).congr ?_
        intro x
        change (0 : Bits (Window.Position R)) = Payload.stat r (slot n r x.B.request) R (j,true)
        rw [Payload.stat,blank]
        rfl
    · rintro ⟨j,c⟩
      cases c
      · exact hv.wire (fun c => .inl (j,c))
      · refine (Bus.constant E 0).congr ?_
        intro x
        change (0 : Bits (RecordWires m g)) = Payload.data (slot n r x.B.request) x.x (j,true)
        rw [Payload.data,blank]
        rfl
  · intro I E hv _ ho
    rintro (⟨j,c⟩|⟨j,c⟩)
    · exact (ho (j,false) c).mono (Nat.le_succ _)
    · exact (hv (.inr (j,c))).mono (by omega)

end Instance

open CoulombDynamics.Uniform

abbrev Port (z : FinalTime.Stage) (r : ScalarSample p T b) (n m g q d s R : ℕ) :=
  Branch.Ports (Store m g q R) z n m q (r.records n) d s

def width (H q b d s R J : ℕ) :=
  Branch.driverWidth H q b d s R (H+1) 1 (Branch.storeCost H 1+1) J

def cost (D H q b d s R J : ℕ) :=
  Branch.driverCost D H q b d s R (H+1) 1 (Branch.storeCost H 1+1) J

def Works (h : 0 < r.beta) (u δ : ℝ) {a : ℕ} (A : RawScheme (Port z r n m g q d s R) a) :=
  ∀ v : Instance z h n m g q d s u δ,
    A.Displays s v.j.val (v.B.first (v.start R))
      (v.B.last h u δ (v.finish R)) (v.B.answer h u δ).polar

def engine (z : FinalTime.Stage) (h : 0 < r.beta) (g : ℕ)
    (hs : Branch.Shape r n m q (r.records n) d s H) {t : ℕ}
    (hr : r.records n ≤ 2^t) (hR : b+t+2 ≤ R) (hu : RationalWord H u) (hd : RationalWord H δ) :
    { A : RawScheme (Port z r n m g q d s R) (width H q b d s R (bandsNeeded n m)) //
      (∀ mask, (A.protect.check s mask).budget ≤ cost
        (Fintype.card (Port z r n m g q d s R)) H q b d s R (bandsNeeded n m)) ∧
      Works h u δ A } :=
  (Instance.access (z:=z) (g:=g) (h:=h) (u:=u) (δ:=δ) hs.records R).engine hs
    (fun v => v.reach) hr hR hu hd

end Direct
end CoulombDynamics.Leaf
