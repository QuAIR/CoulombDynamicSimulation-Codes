module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Workspace.Routing.Stride

/-!
# Absolute gate indices for a sorting network

Divide by the common switch length to locate a comparison and its
local instruction. A second division by the row count locates the layer.
Each retained comparison flag is addressed by exactly those two indices.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Routing

open Execution
set_option synthInstance.maxSize 2048

variable {k w i j r : ℕ} {I : Type}

/-- The same enumeration that the parallel comparison loop uses. -/
def comparison (k : ℕ) (i : Index k) : Index k :=
  ((Address.entries _) : List (Index k))[i.val]'(by simp [Index])

theorem stage_get (e : Layer k) (i : Index k) [Fintype I] [Address I]
    (hr : r < (switching w I).length) :
    (stage w I e)[(switching w I).length*i.val+r]? =
    (switching w I)[r]?.map (Instruction.map (atPair e (comparison k i))) := by
  unfold stage across sweep sequential
  rw [stride _ _ (fun a => Code.length_onWires _ _) (by simp [Index]) hr,
    Code.onWires,List.getElem?_map]
  rfl

def sortRow (j : Fin (sort k true).length) (i : Index k) (s : Bool) : Index (k+1) :=
  ⟨sortWire k true j.val i.val s,by rw [sortWire_eq _ _ j.isLt]; exact Fin.isLt _⟩

def address (j : Fin (sort k true).length) (i : Index k) : Switch w I → SortWires k w I
  | .inl (.inl a) => .inl (sortRow j i false,a)
  | .inl (.inr a) => .inl (sortRow j i true,a)
  | .inr b => .inr (j,i,b)

theorem sortRow_eq (j : Fin (sort k true).length) (i : Index k) (s : Bool) :
    sortRow j i s = (sort k true).get j (if s then .inr i else .inl i) :=
  Fin.ext (sortWire_eq _ _ j.isLt _ _)

theorem address_eq (j : Fin (sort k true).length) (i : Index k) (a : Switch w I) :
    address j i a = historyAt j (atPair ((sort k true).get j) i a) := by
  rcases a with ((a|a)|a) <;> simp [address,sortRow_eq] <;> rfl

def switchAt (j : Fin (sort k true).length) (i : Index k) :
    Switch w I ↪ SortWires k w I where
  toFun := address j i
  inj' a b h := by
    rw [address_eq,address_eq] at h
    exact (atPair _ _).injective ((historyAt _).injective h)

theorem get_switch [Fintype I] [Address I] (j : Fin (sort k true).length) (i : Index k)
    (hr : r < (switching w I).length) :
    (sortCircuit k w I)[(switching w I).length*2^k*j.val+
      ((switching w I).length*i.val+r)]? =
    (switching w I)[r]?.map (Instruction.map (switchAt j (comparison k i))) := by
  have hi : (switching w I).length*i.val+r < (switching w I).length*2^k :=
    (Nat.add_lt_add_left hr _).trans_le (by rw [← Nat.mul_succ]; gcongr; exact i.isLt)
  rw [sortCircuit,run_get _ _ _ j hi,stage_get _ i hr,Option.map_map]
  have he : switchAt (w:=w) (I:=I) j (comparison k i) =
      (atPair ((sort k true).get j) (comparison k i)).trans (historyAt j) :=
    Function.Embedding.ext (address_eq j _)
  rw [he]
  congr 1
  funext a
  cases a <;> rfl

variable (k w : ℕ) (I : Type) [Fintype I] [Address I]

theorem sort_exact :
    (sortCircuit k w I).length = (switching w I).length * 2^k * layerCount k := by
  rw [sortCircuit,run_exact,sort_count]

def gateAt (t : ℕ) : Option (Instruction (SortWires k w I)) :=
  let d := (switching w I).length
  let L := d*2^k
  if h : t < L*layerCount k then
    have hj : t/L < (sort k true).length := by rw [sort_count]; exact Nat.div_lt_of_lt_mul h
    have hL : 0 < L := by by_contra! he; rw [show L=0 by omega,zero_mul] at h; omega
    have hi : (t%L)/d < 2^k := Nat.div_lt_of_lt_mul (Nat.mod_lt t hL)
    (switching w I)[t%L%d]?.map
      (Instruction.map (switchAt ⟨_,hj⟩ (comparison k ⟨_,hi⟩)))
  else none

theorem gateAt_eq (t : ℕ) : gateAt k w I t = (sortCircuit k w I)[t]? := by
  let d := (switching w I).length
  let L := d*2^k
  by_cases h : t < L*layerCount k
  · have hd : 0 < d := by
      obtain h|h := Nat.eq_zero_or_pos d
      · simp_all [L]
      exact h
    have hL : 0 < L := by unfold L; positivity
    let j : Fin (sort k true).length := ⟨t/L,by rw [sort_count]; exact Nat.div_lt_of_lt_mul h⟩
    let i : Index k := ⟨(t%L)/d,Nat.div_lt_of_lt_mul (Nat.mod_lt t hL)⟩
    have he := get_switch j i (w:=w) (I:=I) (r:=t%L%d) (Nat.mod_lt _ hd)
    have hf : d*2^k*j.val+(d*i.val+t%L%d) = t := by
      change L*(t/L)+(d*((t%L)/d)+t%L%d) = t
      rw [Nat.div_add_mod,Nat.div_add_mod]
    rw [show (switching w I).length*2^k*j.val+((switching w I).length*i.val+t%L%d) = t
      from hf] at he
    unfold gateAt
    rw [dite_eq_left h]
    exact he.symm
  unfold gateAt
  rw [dite_eq_right h,List.getElem?_eq_none (by rw [sort_exact]; exact Nat.le_of_not_gt h)]

theorem compiled_gate (t : ℕ) :
    (Code.compile (sortCircuit k w I))[t]? = (gateAt k w I t).map Instruction.gate := by
  rw [gateAt_eq,Code.compile,List.getElem?_map]

theorem reverse_gate (t : ℕ) (ht : t < (switching w I).length * 2^k * layerCount k) :
    (Code.inverse (sortCircuit k w I))[t]? =
      (gateAt k w I ((switching w I).length * 2^k * layerCount k - 1 - t)).map
        Instruction.inverse := by
  rw [gateAt_eq,Code.inverse,List.getElem?_map,List.getElem?_reverse (by rwa [sort_exact]),sort_exact]

end CoulombDynamics.Workspace.Routing
