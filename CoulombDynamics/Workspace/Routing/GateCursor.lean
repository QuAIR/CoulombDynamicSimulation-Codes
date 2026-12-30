module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Workspace.Routing.CompareAt
public import CoulombDynamics.Workspace.Routing.Controllers

/-!
# Compiled division and endpoint lookup for a sorting gate

The entire collection of switches has a single local program.
Only the quotient and remainder computations and endpoint selection
depend on the row or layer. One local program can be reused for
the entire sort and its inverse.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Routing.GateCursor

open Execution CoulombDynamics.Uniform.Machine

inductive Reg
  | layer | cell | instr
  deriving DecidableEq, Fintype

def input (d k t : ℕ) : Reg → ℕ
  | .layer => 2^k
  | .cell => d
  | .instr => t

def span : Expr Reg := .binary .mul (.get .cell) (.get .layer)

def localIndex : Expr Reg := .binary .mod (.get .instr) span

def code : Reg → Expr Reg
  | .layer => .binary .div (.get .instr) span
  | .cell => .binary .div localIndex (.get .cell)
  | .instr => .binary .mod localIndex (.get .cell)

def output (d k t b : ℕ) := Uniform.Machine.tick code (Uniform.Machine.width code b) (input d k t)

variable {d k t b w : ℕ} {I : Type}

theorem divide (hd : d ≤ 2^b) (hk : 2^k ≤ 2^b) (ht : t ≤ 2^b) :
    let x := output d k t b
    x .layer = t/(d*2^k) ∧ x .cell = t%(d*2^k)/d ∧ x .instr = t%(d*2^k)%d := by
  have h (i : Reg) : input d k t i ≤ 2^b := by cases i <;> assumption
  dsimp only
  rw [output,tick_eq _ h]
  exact ⟨rfl,rfl,rfl⟩

def location (j : Fin (sort k true).length) (i : Index k) (s : Bool) : Index (k+1) :=
  ⟨Port.output true s k j.val i.val,by rw [(Port.compiled true s i j).1]; exact Fin.isLt _⟩

theorem location_eq (j : Fin (sort k true).length) (i : Index k) (s : Bool) :
    location j i s = sortRow j i s :=
  Fin.ext ((Port.compiled true s i j).1.trans (sortWire_eq _ _ j.isLt i s).symm)

def wire (j : Fin (sort k true).length) (i : Index k) : Switch w I → SortWires k w I
  | .inl (.inl x) => .inl (location j i false,x)
  | .inl (.inr x) => .inl (location j i true,x)
  | .inr x => .inr (j,i,x)

theorem wire_eq (j : Fin (sort k true).length) (i : Index k) (x : Switch w I) :
    wire j i x = switchAt j i x := by
  change _ = address j i x
  rcases x with ((a|a)|a) <;> simp [wire,location_eq,address]

def bus (j : Fin (sort k true).length) (i : Index k) : Switch w I ↪ SortWires k w I where
  toFun := wire j i
  inj' x y h := by
    rw [wire_eq,wire_eq] at h
    exact (switchAt j i).injective h

variable [Fintype I] [Address I]

def read (k w : ℕ) (I : Type) [Fintype I] [Address I] (t b : ℕ) :
    Option (Instruction (SortWires k w I)) :=
  let y := output (switching w I).length k t b
  if hj : y .layer < layerCount k then
    if hi : y .cell < 2^k then
      (switching w I)[y .instr]?.map
        (Instruction.map (bus ⟨y .layer,by rwa [sort_count]⟩ (comparison k ⟨_,hi⟩)))
    else none
  else none

theorem read_eq (hd : (switching w I).length ≤ 2^b) (hk : 2^k ≤ 2^b) (ht : t ≤ 2^b)
    (hf : t < (sortCircuit k w I).length) :
    read k w I t b = (sortCircuit k w I)[t]? := by
  obtain ⟨hl,hc,hr⟩ := divide hd hk ht
  rw [sort_exact] at hf
  have hL := Nat.div_lt_of_lt_mul hf
  have hi : t%((switching w I).length*2^k)/(switching w I).length < 2^k := by
    apply Nat.div_lt_of_lt_mul
    apply Nat.mod_lt
    have := Nat.pos_of_mul_pos_right ((Nat.zero_le t).trans_lt hf)
    assumption
  have he (j : Fin (sort k true).length) (i : Index k) :
      bus (w:=w) (I:=I) j i = switchAt j i := Function.Embedding.ext (wire_eq j i)
  rw [← gateAt_eq]
  simp only [read,gateAt,hl,hc,hr,hL,hi,hf,dite_true,he]

def time (k : ℕ) := instructions code 1 + 2 * instructions Port.code (k+2)

def space (k b : ℕ) := storage code b + 2 * storage Port.code (2*k+4)

theorem compiled (hd : (switching w I).length ≤ 2^b) (hk : 2^k ≤ 2^b) (ht : t ≤ 2^b)
    (hf : t < (sortCircuit k w I).length) :
    (read k w I t b).map Instruction.gate = (Code.compile (sortCircuit k w I))[t]? ∧
    time k ≤ factor code + 2*(factor Port.code*(k+2)) ∧
    space k b ≤ factor code * (b+1) + 2*(factor Port.code*(2*k+5)) := by
  rw [read_eq hd hk ht hf,Code.compile,List.getElem?_map]
  obtain ⟨ha,hb⟩ := costs code 1 b
  obtain ⟨hc,hd⟩ := costs Port.code (k+2) (2*k+4)
  simp only [Nat.mul_one] at ha
  exact ⟨rfl,Nat.add_le_add ha (Nat.mul_le_mul_left _ hc),
    Nat.add_le_add hb (Nat.mul_le_mul_left _ hd)⟩

end CoulombDynamics.Workspace.Routing.GateCursor
