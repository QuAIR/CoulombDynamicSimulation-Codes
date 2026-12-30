module

public import CoulombDynamics.Partition.MarkedRun

/-!
# Travel and word charges for the labelled reader

The labels are forwarded along the selected path only. The itinerary
below is used solely to count steps. The implementation is the packed
reader in MarkedRun and stores no itinerary.
-/

@[expose] public section
noncomputable section

namespace CoulombDynamics.Partition.Window.Driver.LocalLabels

open Execution Macro ColorWord CoulombDynamics.Uniform
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

variable {N Q P H m g w S z k : ℕ} {leaf : Overhead} {β : Type}
  {C : Driver leaf N Q P H m g w} (a : C.LocalLabels z) (u : Overhead)
  (hS : 0 < S) (hs : S ≤ 2*N) (hv : budget leaf H ≤ u H)

def itinerary (hS : 0 < S) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | j+1, v => if v = 0 then [] else v :: itinerary hS j (a.readPacked u hS v).bank

include hs hv in
theorem itinerary_eq (consume : β → Tagged (Registers u H S w m g) z → β)
    (b : β) (t j : ℕ) :
    a.itinerary u hS j (a.run u hS consume t b).2 =
      C.counters u S j (a.run u hS consume t b).2 := by
  induction j generalizing t with
  | zero => rfl
  | succ j ih =>
    have hk := (a.progress u hS hs hv consume t b).1
    rw [itinerary,counters]
    split
    · rfl
    rename_i hn
    have he : (a.run u hS consume (t+1) b).2 =
        (a.readPacked u hS (a.run u hS consume t b).2).bank := by
      unfold run at *
      rw [pump_succ]
      simp only [ite_eq_right hn]
    rw [← (a.same_access u hS hs hv hk).2,← he,ih]

include hs hv in
theorem itinerary_counters (j : ℕ) :
    a.itinerary u hS j 1 = C.counters u S j 1 :=
  a.itinerary_eq u hS hs hv (fun (_ : Unit) _ => ()) () 0 j

/-- One sign and one extra endpoint bit per word, plus the π flag. -/
def labelBits (z : ℕ) : ℕ := 4*(z+2)+1

def charged (hS : 0 < S) (k : ℕ) : ℕ :=
  C.accessCharge u S k + ((C.compressedStack u S k).length+1) * labelBits z
    + (a.readPacked u hS k).access

def labelRate (leaf u l : Overhead) : Overhead :=
  accessRate leaf u + (Overhead.input+1)*(4*(l+2)+1) + (2*u+1+u)

include hS hs hv in
theorem walk_charge (k : ℕ) : C.accessCharge u S k ≤ accessRate leaf u H := by
  obtain ⟨hl,hsafe⟩ := C.stack_safe u hS hs hv k
  have he := (sum_le (fun x hx => C.frame_le (hsafe x hx))).trans (Nat.mul_le_mul_right _ hl)
  have hi : (C.issue u S k).access ≤ 2*u H + 1 + u H := by
    rw [C.walk_issue u hS hs hv]
    exact ((C.walk u hS hs hv).per_dispatch k).access
  exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 he)
    (Nat.mul_le_mul_right _ hl)) hi

include hs hv in
theorem charged_le (l : Overhead) (hz : z ≤ l H)
    (hk : k < 2^Walk.cursorBits S (u H) (u H)) :
    a.charged u hS k ≤ labelRate leaf u l H := by
  have hl : (C.compressedStack u S k).length ≤ H := by
    rw [compressedStack,List.length_map]
    exact (C.stack_safe u hS hs hv k).1
  have he : labelBits z ≤ 4*(l H+2)+1 := by unfold labelBits; omega
  have ha := (a.same_access u hS hs hv hk).1
  have hi : (C.issue u S k).access ≤ 2*u H + 1 + u H := by
    rw [C.walk_issue u hS hs hv]
    exact ((C.walk u hS hs hv).per_dispatch k).access
  exact Nat.add_le_add (Nat.add_le_add (walk_charge (C:=C) u hS hs hv k)
    (Nat.mul_le_mul (Nat.succ_le_succ hl) he)) (ha.trans_le hi)

include hs hv in
theorem visited (consume : β → Tagged (Registers u H S w m g) z → β)
    (b : β) (t j : ℕ) (hk : k ∈ a.itinerary u hS j (a.run u hS consume t b).2) :
    k < 2^Walk.cursorBits S (u H) (u H) := by
  induction j generalizing t with
  | zero => simp [itinerary] at hk
  | succ j ih =>
    rw [itinerary] at hk
    split at hk
    · contradiction
    rename_i hn
    rcases List.mem_cons.mp hk with rfl | hk
    · exact (a.progress u hS hs hv consume t b).1
    have he : (a.run u hS consume (t+1) b).2 =
        (a.readPacked u hS (a.run u hS consume t b).2).bank := by
      unfold run at *
      rw [pump_succ]
      simp only [ite_eq_right hn]
    rw [← he] at hk
    exact ih _ hk

def total (hS : 0 < S) : ℕ :=
  ((a.itinerary u hS (Walk.fuel S (u H)) 1).map (a.charged u hS)).sum

def wholeRate (leaf u l : Overhead) : Overhead := u * (u+2) * labelRate leaf u l

include hs hv in
theorem total_le (l : Overhead) (hz : z ≤ l H) :
    a.total u hS ≤ (S+1)*wholeRate leaf u l H := by
  let j := Walk.fuel S (u H)
  have hv' : ∀ k ∈ a.itinerary u hS j 1, k < 2^Walk.cursorBits S (u H) (u H) :=
    fun _ hk => a.visited u hS hs hv (fun (_ : Unit) _ => ()) () 0 j hk
  have hn : (a.itinerary u hS j 1).length ≤ j := by
    rw [a.itinerary_counters u hS hs hv]
    exact C.counters_length u S j _
  refine (sum_le (l:=a.itinerary u hS j 1)
    (fun k hk => a.charged_le u hS hs hv l hz (hv' k hk))).trans ?_
  refine (Nat.mul_le_mul_right _ hn).trans_eq ?_
  change ((S+1)*u H*(u H+2)) * labelRate leaf u l H =
    (S+1)*(u H*(u H+2)*labelRate leaf u l H)
  simp only [Nat.mul_assoc]

end CoulombDynamics.Partition.Window.Driver.LocalLabels
