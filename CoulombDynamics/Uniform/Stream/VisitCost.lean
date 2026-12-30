module

public import CoulombDynamics.Uniform.Stream.BankRates
public import CoulombDynamics.Uniform.Stream.PacedGates

/-!
# Classical work at each event and on each output prefix
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Uniform.Meter

open Execution Rotation Rotation.Interpreter Stream.Cursor

variable {α W : Type} {L n k b : ℕ} {u v r p : Overhead}

def renderCost (b : ℕ) (s : Option (Source W)) :=
  ((s.map (Bank.bill b)).getD 0)

def pay (b unit overhead : ℕ) (access : ℕ) (s : Option (Source W)) : ℕ :=
  (access+1)*(unit+1) + renderCost b s + overhead

/-- One output and one unit for each visited node, child probe and
inspected position. The price can include an additional fixed polynomial
per access. Only hits require the two integer programs. -/
def rate (v r p u : Overhead) (fixed : ℕ) :=
  (3*v+1+1)*(u+1) + Bank.work p r + Overhead.const fixed

theorem clocked {fixed a : ℕ} {s : Option (Source W)}
    (ha : a ≤ 3*v L+1) (hs : ∀ x ∈ s, Admitted (r L) x) (p u : Overhead) :
    pay (p L) (u L) fixed a s ≤ rate v r p u fixed L := by
  have he : renderCost (p L) s ≤ Bank.work p r L := by
    cases s with
    | none => exact Nat.zero_le _
    | some x => exact (Bank.equipment (hs x rfl) p).2.2
  exact Nat.add_le_add_right
    (Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.add_le_add_right ha 1)) he) _

/-- Extra cost at any one preparation or restoration slot. -/
theorem single (v r p u : Overhead) (fixed L : ℕ) : u L+1 ≤ rate v r p u fixed L := by
  change _ ≤ (3*v L+1+1)*(u L+1) + Bank.work p r L + fixed
  exact (Nat.le_mul_of_pos_left _ (by omega)).trans
    ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))

theorem sum (l : List ℕ) (h : ∀ z ∈ l, z ≤ k) : l.sum ≤ l.length * k := by
  induction l with
  | nil => simp
  | cons z l ih =>
    rw [List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm (l.length*k)]
    exact Nat.add_le_add (h z List.mem_cons_self)
      (ih (fun t ht => h t (List.mem_cons_of_mem _ ht)))

def book (n price : ℕ) (l : List ℕ) :=
  List.replicate n price ++ l ++ List.replicate n price

/-- Exact number of charges, including both ends. Every emitted
prefix satisfies the corresponding total work estimate. -/
structure Bound (k n : ℕ) (l : List ℕ) : Prop where
  count : l.length = n
  perGate : ∀ z ∈ l, z ≤ k
  prefixBound : ∀ j, (l.take j).sum ≤ min j n*k
  total : l.sum ≤ n*k

theorem book_bound {price size : ℕ} {l : List α} {f : α → ℕ}
    (h : ∀ x ∈ l, f x ≤ k) (hp : price ≤ k) (hl : l.length = size) (n : ℕ) :
    Bound k (n+size+n) (book n price (l.map f)) := by
  let t := book n price (l.map f)
  have he : t.length = n+size+n := by
    simp only [t,book,List.length_append,List.length_replicate,List.length_map,hl]
  have hu : ∀ z ∈ t, z ≤ k := by
    intro z hz
    simp only [t,book,List.mem_append,List.mem_replicate,List.mem_map] at hz
    rcases hz with ((⟨_,rfl⟩ | ⟨x,hx,rfl⟩) | ⟨_,rfl⟩)
    · exact hp
    · exact h x hx
    · exact hp
  refine ⟨he,hu,?_,(sum t hu).trans_eq (by rw [he])⟩
  intro j
  have hv := sum (t.take j) (k:=k) (fun _ hm => hu _ (List.mem_of_mem_take hm))
  rw [List.length_take,he] at hv
  exact hv

end CoulombDynamics.Uniform.Meter
