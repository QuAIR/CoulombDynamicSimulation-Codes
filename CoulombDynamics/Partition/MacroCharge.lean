module

public import CoulombDynamics.Partition.MacroWords
public import CoulombDynamics.Partition.Addressed

/-!
# Dispatch, path construction and cache charges for the numerical printer

We charge a complete evaluation of both child extent tables at each
visited frame, both on descent and on the return. This also covers
unreachable cells, repeated calls and all the terminal guards.
-/

@[expose] public section
noncomputable section

namespace CoulombDynamics.Partition.Window.Driver

open Execution Overhead Macro Schedule ColorWord WidthCache CoulombDynamics.Uniform
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

variable {N Q P S w H m g k d warm limit : ℕ} {leaf : Overhead}
  (C : Driver leaf N Q P H m g w) (u : Overhead)

def queryCharge (d warm S : ℕ) : ℕ :=
  let l := script Q S d d warm
  steps C.compactSpace l + bits C.compactSpace (extentDigits leaf H) l + Generator.cost H d d warm

def frameCharge (x : Macro.Frame) : ℕ :=
  let j := x.request.job
  let d := x.level
  ((C.fixed d j).orient x.request.rev).nodes +
    (C.queryCharge d (j.warm-1) (nextF Q j.warm j.slots) +
      C.queryCharge d (j.warm-1) (nextI Q j.warm j.slots))

def frameRate (leaf : Overhead) : Overhead :=
  let q := extentWork leaf + extentStorage leaf + Generator.queryRate
  37 + (q+q)

theorem query_le (hd : d ≤ H) (warm : ℕ) (hS : 0 < S) (hs : S ≤ 2*N)
    (hw : warm ≤ H) :
    C.queryCharge d warm S ≤ extentWork leaf H + extentStorage leaf H + Generator.queryRate H := by
  rw [queryCharge,C.compactSpace_eq]
  let h := C.extent_cost hd warm hS hs
  exact Nat.add_le_add (Nat.add_le_add h.1 h.2) (Generator.queryRate_le hd hw)

theorem frame_le {x : Macro.Frame} (h : C.FrameSafe limit k x) :
    C.frameCharge x ≤ frameRate leaf H := by
  obtain ⟨hd,⟨hl,_⟩,_⟩ := h
  have hf := hl.positive
  have hs := hl.capacity
  have ht := Nat.le_of_succ_le hd
  have hw : x.request.job.warm-1 ≤ H := by
    have := hl.warm
    have := C.room.four.trans C.room.Qle
    omega
  exact Nat.add_le_add (C.fixed_nodes ..) (Nat.add_le_add
    (C.query_le ht _ (nextF_pos C.order_pos _ hf) ((nextF_le ..).trans hs) hw)
    (C.query_le ht _ (nextI_pos C.order_pos _ hf) ((nextI_le ..).trans hs) hw))

theorem sum_le {α : Type} {l : List α} {f : α → ℕ} {c : ℕ} (h : ∀ x ∈ l, f x ≤ c) :
    (l.map f).sum ≤ l.length * c := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm _ c]
    exact Nat.add_le_add (h _ List.mem_cons_self) (ih (fun a ha => h a (List.mem_cons_of_mem _ ha)))

/-- The extra stack is the complete store for the numerical call frames.
The stream interface separately counts nodes, probes and burst scans. -/
def accessCharge (S k : ℕ) : ℕ :=
  let f := C.stack u S k
  2 * (f.map C.frameCharge).sum + f.length * (6*wordBits u H+1) + (C.issue u S k).access

def accessRate (leaf u : Overhead) : Overhead :=
  2 * (input * frameRate leaf) + stackBits u + (2*u+1+u)

theorem access_le (h : Addressed leaf u) (hv : budget leaf H ≤ u H)
    (hS : 0 < S) (hs : S ≤ 2*N) (k : ℕ) :
    C.accessCharge u S k ≤ accessRate leaf u H := by
  obtain ⟨hl,hsafe⟩ := C.stack_safe u hS hs hv k
  have he := (sum_le (fun x hx => C.frame_le (hsafe x hx))).trans (Nat.mul_le_mul_right _ hl)
  obtain ⟨x,hx⟩ := (h C hS hs).2.2.1
  have hi : (C.issue u S k).access ≤ 2*u H + 1 + u H := by
    rw [hx]
    exact (x.per_dispatch k).access
  exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 he)
    (Nat.mul_le_mul_right _ hl)) hi

/-- Chronological numerical cursors, used only in the accounting proof. -/
def counters (S : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | j+1, z => if z = 0 then [] else z :: counters S j (C.issue u S z).bank

theorem counters_length (S j z : ℕ) : (C.counters u S j z).length ≤ j := by
  induction j generalizing z with
  | zero => rfl
  | succ j ih =>
    rw [counters]
    split
    · exact Nat.zero_le _
    rw [List.length_cons]
    exact Nat.succ_le_succ (ih _)

def totalCharge (S : ℕ) : ℕ :=
  ((C.counters u S (Walk.fuel S (u H)) 1).map (C.accessCharge u S)).sum

def totalRate (leaf u : Overhead) : Overhead := u * (u+2) * accessRate leaf u

theorem total_le (h : Addressed leaf u) (hv : budget leaf H ≤ u H)
    (hS : 0 < S) (hs : S ≤ 2*N) :
    C.totalCharge u S ≤ (S+1)*totalRate leaf u H := by
  refine (sum_le (l:=C.counters u S (Walk.fuel S (u H)) 1)
    (fun k _ => C.access_le u h hv hS hs k)).trans ?_
  refine (Nat.mul_le_mul_right _ (C.counters_length u S _ _)).trans_eq ?_
  change ((S+1)*u H*(u H+2)) * accessRate leaf u H =
    (S+1)*(u H*(u H+2)*accessRate leaf u H)
  simp only [Nat.mul_assoc]

end CoulombDynamics.Partition.Window.Driver
