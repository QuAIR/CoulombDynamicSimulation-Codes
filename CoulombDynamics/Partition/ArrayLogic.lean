module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Workspace.Multiplex

/-!
# Small arrays within one row

The two combinators below use the finite gate tables of `Network`.
Only arrays of polynomially bounded length are ever processed inside
a row. Whole arrays of records are handled by parallel scans.
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.Row

open Workspace Workspace.Network Execution

variable {I O J : Type} [Fintype I] [DecidableEq I] [Fintype O] [Address O] [DecidableEq O]
  {a b : ℕ} (matchBit : J → Network I Unit) (p : J → Network I O)

def choose : List J → Network I O
  | [] => constant I 0
  | j :: l => mux (matchBit j) (p j) (choose l)

theorem choose_none (l : List J) (x : Bits I) (h : ∀ j ∈ l, (matchBit j).run x () ≠ 1) :
    (choose matchBit p l).run x = 0 := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    rw [choose,run_mux,ite_eq_right (h j List.mem_cons_self)]
    exact ih (fun i hi => h i (List.mem_cons_of_mem _ hi))

theorem choose_some (l : List J) (x : Bits I) (j : J) (hj : j ∈ l)
    (h : ∀ i, (matchBit i).run x () = 1 ↔ i = j) : (choose matchBit p l).run x = (p j).run x := by
  induction l with
  | nil => contradiction
  | cons i l ih =>
    rw [choose,run_mux]
    split
    · rename_i hi
      rw [(h i).mp hi]
    · rename_i hi
      exact ih ((List.mem_cons.mp hj).resolve_left (Ne.symm (mt (h i).mpr hi)))

theorem size_choose (l : List J) (hm : ∀ j, (matchBit j).size ≤ a) (hp : ∀ j, (p j).size ≤ b) :
    (choose matchBit p l).size ≤ Fintype.card O +
      l.length * (a + b + Fintype.card O ^ 2 + 28 * Fintype.card O + 1) := by
  induction l with
  | nil => simp [choose]
  | cons i l ih =>
    rw [choose,List.length_cons,Nat.succ_mul]
    refine (size_mux ..).trans ?_
    have hmi := hm i
    have hpi := hp i
    omega

variable [Fintype J] [Address J] [DecidableEq J]

def readAt (p : Network I O) (j : O) : Network I Unit := p.thenNet (bit j)

def collect : Network I (J × O) :=
  let e := (Address.number (J × O)).symm
  (bundle (fun i => readAt (p (e i).1) (e i).2)).thenNet (unpack (J × O))

theorem run_collect (x : Bits I) (j : J) (i : O) :
    (collect p).run x (j,i) = (p j).run x i := by
  simp [collect,unpack,readAt]

def collectCost (j o b : ℕ) := (j*o) * (b+1+o+j*o+1) + j*o + j*o

theorem size_collect (h : ∀ j, (p j).size ≤ b) :
    (collect p).size ≤ collectCost (Fintype.card J) (Fintype.card O) b := by
  let e := (Address.number (J × O)).symm
  have hu (i : Fin (Fintype.card (J × O))) :
      (readAt (p (e i).1) (e i).2).size ≤ b + 1 + Fintype.card O := by
    rw [readAt,size_thenNet,size_bit]
    exact Nat.add_le_add_right (Nat.add_le_add_right (h _) _) _
  have ha := size_bundle _ hu
  dsimp only [collect]
  rw [size_thenNet,size_unpack,Fintype.card_fin]
  refine (Nat.add_le_add_right (Nat.add_le_add_right ha _) _).trans ?_
  rw [Fintype.card_prod]
  exact le_rfl

end CoulombDynamics.Partition.Row
