module

public import CoulombDynamics.Endpoints.Pairing

/-!
# Pairing by a read-only order of the input records

A supplied list of all record numbers stores the two endpoints of each
designated pair first. Its remaining entries are unrestricted subject
to injectivity. Each data-wire occurrence uses one lookup. The inverse
of the list is not used to generate any gate.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Borrow.Listing

open Model Execution CoulombDynamics.FinalTime

variable {n k m g w d : ℕ} {p : Parameters} {T ε G : ℝ} {D A : Type}

def front (hk : 2*k ≤ n) : Pairing n k := pairs 0 (by omega)

/-- Rotate the last complete donor pairs to the front of the external list. -/
def roll (n k : ℕ) : Equiv.Perm (Fin n) where
  toFun i :=
    let b := 2*(n/2-k)
    ⟨if i.val < b then i.val+(n-b) else i.val-b, by dsimp [b]; split <;> omega⟩
  invFun j :=
    let b := 2*(n/2-k)
    ⟨if j.val < n-b then b+j.val else j.val-(n-b), by dsimp [b]; split <;> omega⟩
  left_inv i := by
    apply Fin.ext
    dsimp
    split_ifs <;> omega
  right_inv i := by
    apply Fin.ext
    dsimp
    split_ifs <;> omega

theorem roll_donor (hk : 2*k ≤ n) (i : Fin k × Bool) :
    roll n k (donors n k hk i) = front hk i := by
  apply Fin.ext
  simp [roll,front,donors,pairs]
  split <;> omega

/-- The read-only input needs only the forward evaluation of the order. -/
def rename (k : ℕ) (order : Fin n ↪ Fin n) : Equiv.Perm (Fin n) :=
  (roll n k).trans (Equiv.ofBijective order
    (Finite.injective_iff_bijective.mp order.injective))

def read (hk : 2*k ≤ n) (order : Fin n ↪ Fin n) : Pairing n k := (front hk).trans order

theorem rename_donor (hk : 2*k ≤ n) (order : Fin n ↪ Fin n) (i : Fin k × Bool) :
    rename k order (donors n k hk i) = read hk order i := by
  change order (roll n k (donors n k hk i)) = _
  rw [roll_donor]
  rfl

def wire (k : ℕ) (order : Fin n ↪ Fin n) : Wires n D A → Wires n D A
  | .inl (i,v) => .inl (order (roll n k i),v)
  | .inr a => .inr a

theorem wire_number (k : ℕ) (order : Fin n ↪ Fin n) (a : Wires n D A) :
    number D A (rename k order) a = wire k order a := by
  rcases a with ⟨i,v⟩|a <;> rfl

def mapGate (k : ℕ) (order : Fin n ↪ Fin n) (a : Gate (Wires n D A)) :
    Gate (Wires n D A) :=
  Gate.map (number D A (rename k order)).toEmbedding a

theorem gate_wire (k : ℕ) (order : Fin n ↪ Fin n) (a : Gate (Wires n D A))
    (i : Fin a.token.width) : (mapGate k order a).wires i = wire k order (a.wires i) :=
  wire_number k order _

theorem gate_calls (k : ℕ) (order : Fin n ↪ Fin n) (a : Gate (Wires n D A)) :
    (mapGate k order a).token = a.token ∧ (mapGate k order a).token.width ≤ 2 :=
  ⟨rfl,by change a.token.width ≤ 2; have := a.token.legal; omega⟩

def mapProgram (k : ℕ) (order : Fin n ↪ Fin n) (a : Program (Wires n D A)) :
    Program (Wires n D A) := a.map (mapGate k order)

theorem get_gate (k : ℕ) (order : Fin n ↪ Fin n) (a : Program (Wires n D A)) (i : ℕ) :
    (mapProgram k order a)[i]? = a[i]?.map (mapGate k order) := List.getElem?_map

theorem length (k : ℕ) (order : Fin n ↪ Fin n) (a : Program (Wires n D A)) :
    (mapProgram k order a).length = a.length := List.length_map _

theorem run [DecidableEq A] [DecidableEq D] (k : ℕ) (order : Fin n ↪ Fin n) {a : Program (Wires n D A)} (h : RunsIn a d) :
    RunsIn (mapProgram k order a) d := h.map _

theorem clean [Fintype A] [DecidableEq A] (hk : 2*k ≤ n) (order : Fin n ↪ Fin n)
    {a : Program (Wires n (RecordWires m g) A)}
    (h : Clean (legal n m g A) (Paired (donors n k hk)) a (lab p T) ε) :
    Clean (legal n m g A) (Paired (read hk order)) (mapProgram k order a) (lab p T) ε :=
  h.number (rename k order) (permOp_lab _ _ _)
    (fun _ hψ => paired_number _ _ _ (rename_donor hk order) hψ)

theorem uniform (hk : 2*k ≤ n)
    (h : AtDepth (Paired (donors n k hk)) (lab p T : Op n m g) ε w G d) :
    ∃ a : Program (Wires n (RecordWires m g) (Fin w)), (a.length:ℝ) ≤ G ∧ RunsIn a d ∧
      ∀ order : Fin n ↪ Fin n,
        Clean (legal n m g _) (Paired (read hk order)) (mapProgram k order a) (lab p T) ε ∧
        (mapProgram k order a).length = a.length ∧ RunsIn (mapProgram k order a) d := by
  obtain ⟨a,ha,hg,hd⟩ := h
  exact ⟨a,hg,hd,fun order => ⟨clean hk order ha,length _ _ _,run _ _ hd⟩⟩

end CoulombDynamics.Workspace.Borrow.Listing
