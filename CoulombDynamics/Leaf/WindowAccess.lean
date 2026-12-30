module

public import CoulombDynamics.Leaf.WindowRows

/-!
# Concrete access to the loaded interval

The cache scans the local window in both directions. For a
selected slot the payload is replaced by its updated record.
Other payloads and all header fields pass through unchanged.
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


open CoulombDynamics.Uniform
namespace Branch

variable {X : Type*} {D I : Type} {E : X → I → ℤ} {a H ℓ : ℕ}
  {B : X → Branch z r n m g q w d s} {v v' : X → Bits D}
  {u δ : ℝ} {h : 0 < r.beta} {y : X → Config n m g}

variable {c l R t : ℕ}

namespace WindowData
variable (D' : ∀ i, WindowData R (B i))

def headerCost (R : ℕ) := wordCost R 1
def pickCost (H R q w : ℕ) :=
  Request.Encoded.hitCost q (loadCost H q (headerCost R)) w
def readCost (H R q w : ℕ) := Bus.selectCost w (pickCost H R q w) 1 1
def writeCost (H R q w : ℕ) :=
  Bus.selectCost (q+1) (pickCost H R q w) (storeCost H (readCost H R q w)) 1 + 1

def fetch (hv : Bus E 1 (fun i => (D' i).array (B i).config))
    (hr : Encoded E H (headerCost R) B) :
    Loaded E R (readCost H R q w) B := by
  have hm (i : Position q) (j : Fin w) :
      Flag E (pickCost H R q w)
        (fun x => (B x).request.Picks (B x).count i.1.val j.val) :=
    hr.hit _ j.isLt
  constructor
  · intro i
    exact Bus.select (hm i) (fun j => hv.wire (headerLane j i.2)) (Bus.constant E 0)
      (fun x j hj => (D' x).stat_hit j i hj) (fun x hx => (D' x).stat_miss i hx)
  · intro i
    exact Bus.select (hm i) (fun j => hv.wire (dataLane j i.2)) (Bus.constant E 0)
      (fun x j hj => (D' x).data_hit _ j i hj) (fun x hx => (D' x).data_miss i hx)

def scatter (hm : ∀ i, (B i).Moves h u δ (y i))
    (hv : Bus E 1 (fun i => (D' i).array (B i).config))
    (hr : Encoded E H (headerCost R) B)
    (ho : ∀ i, Bus E (storeCost H (readCost H R q w))
      (fun x => Payload.data (B x).focus (y x) i)) :
    Bus E (writeCost H R q w) (fun i => (D' i).array (y i)) := by
  have h1 : 1 ≤ writeCost H R q w := by unfold writeCost; omega
  rintro ⟨j,k|⟨c,k|k⟩⟩
  · refine ((hv (j,.inl k)).mono h1).congr ?_
    intro i
    exact iff_of_eq (congrArg (· = 1) ((D' i).top _ _ j k))
  · refine ((hv (headerLane j c k)).mono h1).congr ?_
    intro i
    exact iff_of_eq (congrArg (· = 1) ((D' i).static _ _ j c k))
  · let pos (i : Fin (q+1)) : Position q := (Fin.castLE (binarySize_ge _) i,c)
    have hp (i : Fin (q+1)) : Flag E (pickCost H R q w)
        (fun x => (B x).request.Picks (B x).count i.val j.val) := hr.hit _ j.isLt
    have hs := Bus.select (x:=fun i => (D' i).array (y i) ∘ dataLane j c) hp
      (fun i => ho (pos i)) (hv.wire (dataLane j c))
      (fun x i hi => ((D' x).data_hit _ _ (pos i) hi).symm)
      (fun x hx => (D' x).untouched (hm x) j c hx)
    exact (hs k).mono (Nat.le_succ _)

def access (hw : 0 < w) (hm : ∀ i, (B i).Moves h u δ (y i)) (H : ℕ) :
    Access H R (headerCost R) (readCost H R q w) (writeCost H R q w) B
      (fun i => (D' i).array (B i).config) (fun i => (D' i).array (y i)) y := by
  constructor
  · intro I E hv
    exact (hv.wire (headerAt hw 2)).word.congr (fun i => (D' i).counter hw _)
  · intro I E hv
    exact (hv.wire (headerAt hw 3)).word.congr (fun i => (D' i).multiplier hw _)
  · exact fun hv hr => fetch D' hv hr
  · exact fun hv hr ho => scatter D' hm hv hr ho
end WindowData

end Branch
end CoulombDynamics.Leaf
