module

public import CoulombDynamics.Workspace.Routing.Bitonic

/-!
# Direct access to a bitonic comparison

The two endpoints of comparison i in layer j need only the high bits
of i along one path through the sorting recursion. Each step discards
one bit. No layer, permutation table or list of keys is materialized.
-/

@[expose] public section

namespace CoulombDynamics.Workspace.Routing

variable {k : ℕ}

/-- The first endpoint is specified by false and the second by true. -/
def endpoint (e : Layer k) (i : Index k) (side : Bool) :=
  (e (if side then .inr i else .inl i)).val

theorem endpoint_front (e f : Layer k) (i : Index k) (side : Bool) :
    endpoint (stack e f) (front i) side = endpoint e i side := by
  cases side <;> simp [endpoint]

theorem endpoint_back (e f : Layer k) (i : Index k) (side : Bool) :
    endpoint (stack e f) (back i) side = 2^(k+1) + endpoint f i side := by
  cases side <;> simp [endpoint]

def initialWire (k : ℕ) (up : Bool) (i : ℕ) (side : Bool) :=
  if up = side then 2^k+i else i

theorem initialWire_eq (up : Bool) (i : Index k) (side : Bool) :
    initialWire k up i.val side = endpoint (first k up) i side := by
  cases up <;> cases side <;> rfl

/-- Descend into just one of the stacked merge networks. -/
def mergeWire : ℕ → Bool → ℕ → ℕ → Bool → ℕ
  | 0, up, _, i, s => initialWire 0 up i s
  | k+1, up, 0, i, s => initialWire (k+1) up i s
  | k+1, up, j+1, i, s =>
    if i < 2^k then mergeWire k up j i s
    else 2^(k+1) + mergeWire k up j (i-2^k) s

theorem mergeWire_eq (up : Bool) (j : ℕ) (hj : j < (merge k up).length)
    (i : Index k) (s : Bool) :
    mergeWire k up j i.val s = endpoint (merge k up)[j] i s := by
  induction k generalizing j with
  | zero =>
    have : j = 0 := by simp at hj; omega
    subst j
    exact initialWire_eq up i s
  | succ k ih =>
    cases j with
    | zero => exact initialWire_eq up i s
    | succ j =>
      have h : j < (merge k up).length := by simp at hj ⊢; omega
      simp only [merge,List.getElem_cons_succ,List.getElem_zipWith]
      induction i using half_cases with
      | h₀ i =>
        simp only [mergeWire,ite_eq_left (show (front i).val < 2^k from i.isLt),endpoint_front]
        exact ih j h i
      | h₁ i =>
        have h' : ¬ 2^k+i.val < 2^k := by omega
        simp only [mergeWire,val_back,ite_eq_right h',Nat.add_sub_cancel_left,endpoint_back,ih j h]

def layerCount (k : ℕ) := ((k+1)*(k+2))/2

theorem sort_count (k : ℕ) (up : Bool) : (sort k up).length = layerCount k := by
  unfold layerCount
  have := sort_layers k up
  omega

/-- When the chosen layer is in the initial pair of opposite sorts, the
high bit sets the orientation in the selected half. -/
def sortWire : ℕ → Bool → ℕ → ℕ → Bool → ℕ
  | 0, up, j, i, s => mergeWire 0 up j i s
  | k+1, up, j, i, s =>
    if j < layerCount k then
      if i < 2^k then sortWire k true j i s
      else 2^(k+1) + sortWire k false j (i-2^k) s
    else mergeWire (k+1) up (j-layerCount k) i s

theorem sortWire_eq (up : Bool) (j : ℕ) (hj : j < (sort k up).length)
    (i : Index k) (s : Bool) :
    sortWire k up j i.val s = endpoint (sort k up)[j] i s := by
  induction k generalizing up j with
  | zero => exact mergeWire_eq up j hj i s
  | succ k ih =>
    have hl : ((sort k true).zipWith stack (sort k false)).length = layerCount k := by
      simp [sort_count]
    by_cases h : j < layerCount k
    · have h' : j < ((sort k true).zipWith stack (sort k false)).length := by omega
      simp only [sort,List.getElem_append_left h',List.getElem_zipWith,sortWire,ite_eq_left h]
      induction i using half_cases with
      | h₀ i =>
        simp only [ite_eq_left (show (front i).val < 2^k from i.isLt),endpoint_front]
        exact ih true j (by rwa [sort_count]) i
      | h₁ i =>
        have h'' : ¬ 2^k+i.val < 2^k := by omega
        simp only [val_back,ite_eq_right h'',Nat.add_sub_cancel_left,endpoint_back]
        rw [ih false j (by rwa [sort_count])]
    have h' : ((sort k true).zipWith stack (sort k false)).length ≤ j := by omega
    simp only [sort,List.getElem_append_right h',hl,sortWire,ite_eq_right h]
    exact mergeWire_eq ..

end CoulombDynamics.Workspace.Routing
