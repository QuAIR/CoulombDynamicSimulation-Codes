module

public import CoulombDynamics.Workspace.Borrow.Guidance
public import CoulombDynamics.Workspace.Borrow.BitFill

/-!
# Computing the dynamic header bits

The occupied length is shared with the rejection test. Disabled
interpolation branches and rejected samples use a completely blank window.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Borrow

open Execution CoulombDynamics.Partition
open scoped Classical
set_option synthInstance.maxSize 32768

variable {b Q P K w S M N : ℕ} {V X : Type} [Fintype X] [DecidableEq X]

def commandSource (f : Fin w → X) (i slots den : ℕ) : Info w → Source X
  | .inl (.inr (.inr (.inr (t,k)))) =>
    if i < slots ∧ t = 2 then .wire (f k) else
      .literal (descriptors w i slots 0 den (.inl (.inr (.inr (.inr (t,k))))))
  | q => .literal (descriptors w i slots 0 den q)

omit [Fintype X] [DecidableEq X] in
theorem command_read (f : Fin w → X) (x : Bits X) (count : ℕ) (hc : x ∘ f = digits w count)
    (i slots den : ℕ) (q : Info w) :
    Source.read x (commandSource f i slots den q) = descriptors w i slots count den q := by
  rcases q with (u|u|u|⟨t,k⟩)|q
  · simp [commandSource,Source.read,descriptors,Window.header]
    split <;> rfl
  · simp [commandSource,Source.read,descriptors,Window.header]
    split <;> rfl
  · simp [commandSource,Source.read,descriptors,Window.header]
    split <;> rfl
  · have hh : x (f k) = digits w count k := congrFun hc k
    by_cases hi : i < slots <;> fin_cases t <;>
      simp [commandSource,Source.read,descriptors,Window.header,Matrix.cons_val,hi,hh]
  simp [commandSource,Source.read,descriptors,Window.header]
  split <;> rfl

def headerBit (f : Fin w → X) (q : Guide S w) (slots den : ℕ) : Network X Unit :=
  Network.wiring (fun _ => commandSource f q.1.val slots den q.2)

variable [NeZero b] [Fintype V] (D : Seed.BinaryField)

def commandCost (K w M : ℕ) := tagCost K + fitsCost w M + 7 + 1 + 7

def commands (Y : Type) [Fintype Y] [DecidableEq Y] (Q N : ℕ)
    (hb : b ≤ M) (i : Fin K) (j : ZMod b) (q : Guide S w) :
    Routing.Guard (Scored Y K b w) (commandCost K w M) where
  net := ((tagTest _ b w i).times (fitsAll _ K Q N b w)).times
    (headerBit (fun k => .inr (j,k)) q (2*N/b) b)
  size := by
    rw [Network.size_times,Network.size_times,headerBit,Network.size_wiring,
      Fintype.card_unit,commandCost]
    have he : fitsCost w b ≤ fitsCost w M := Nat.add_le_add_left (Nat.mul_le_mul_right _ hb) _
    exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.add_le_add (tagTest_size ..) ((fitsAll_size ..).trans he)) _) _) _

def capacity (b Q P : ℕ) [NeZero b] (z : V → D.carrier) (i : Fin K) (r : Tags (D.Coords Q P) K) :=
  if accepted D b Q P z i r then 2*Fintype.card V / b else 0

theorem qualified_load (hb : b ≤ M) (hd : b < 2^D.digits)
    (hw : Fintype.card V < 2^w) (z : V → D.carrier) (i : Fin K) (j : ZMod b)
    (r : Tags (D.Coords Q P) K) :
    Routing.loadOf (qualified D Q P w hb z i j) (controls D b Q P K w z r) =
      if accepted D b Q P z i r then Load.count (actualColors D b Q P z r.1.1) j else 0 := by
  have h := qualified_count D hb hd hw z i j r id
  by_cases ha : accepted D b Q P z i r
  · simpa [Chosen,ha,Load.count,Load.records] using h
  simpa [Chosen,ha] using h

theorem commands_bit (hb : b ≤ M) (hd : b < 2^D.digits)
    (hw : Fintype.card V < 2^w) (z : V → D.carrier) (i : Fin K) (j : ZMod b)
    (r : Tags (D.Coords Q P) K) (q : Guide S w) :
    (commands (D.Coords Q P) Q (Fintype.card V) hb i j q).bit (controls D b Q P K w z r) =
      descriptors w q.1.val (capacity D b Q P z i r)
        (Routing.loadOf (qualified D Q P w hb z i j) (controls D b Q P K w z r)) b q.2 := by
  let u := controls D b Q P K w z r
  let p := (tagTest _ b w i).times (fitsAll (D.Coords Q P) K Q (Fintype.card V) b w)
  have ht : (tagTest _ b w i).run u () = 1 ↔ Enabled i r :=
    tagTest_run i r (Function.uncurry (loadWord (siteGuards D b Q P K z) w (tagCode _ _ r)))
  have hp : p.run u () = 1 ↔ accepted D b Q P z i r := by
    rw [show p.run u () = _ from Network.run_times _ _ u (),bit_mul_one,ht]
    exact and_congr Iff.rfl (fit_scores D hd hw z r)
  let f : Fin w → Scored (D.Coords Q P) K b w := fun k => .inr (j,k)
  have hc : u ∘ f = digits w (Load.count (actualColors D b Q P z r.1.1) j) := by
    rw [← siteGuards_count D hd]
    rfl
  rw [qualified_load D hb hd hw,capacity]
  change p.run u () * Source.read u (commandSource f q.1.val (2*Fintype.card V/b) b q.2) = _
  by_cases ha : accepted D b Q P z i r
  · rw [hp.mpr ha,one_mul,ite_eq_left ha,ite_eq_left ha,command_read _ _ _ hc]
  have h₀ : p.run u () = 0 := by
    have hn := mt hp.mp ha
    generalize p.run u () = y at hn ⊢
    fin_cases y <;> simp_all
  simp [h₀,ha,descriptors]

end CoulombDynamics.Workspace.Borrow
