module

public import CoulombDynamics.Workspace.Signed
public import CoulombDynamics.Execution.Registers

/-!
# Wire format for a single interval of physical records

A record has two positions. Each can contain an electron, a fixed source,
or padding. The metadata do not depend on the electronic state. Offsets
are relative to the start of the interval, so moving the entire interval
requires no update of its row words.
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.Window

open Execution Workspace Model
open scoped Classical
set_option synthInstance.maxSize 2048

/-- The first flags are validity and source status. The words after them
are the electron number, charge numerator and denominator, then the three
signed position numerators. -/
abbrev Position (w : ℕ) :=
  Unit ⊕ Unit ⊕ Fin w ⊕ Fin w ⊕ Fin w ⊕ (Fin 3 × Workspace.Signed w)

/-- Interval validity, call enable and occupancy, followed by offset,
capacity, occupied length, denominator and original address. -/
abbrev Header (w : ℕ) := Unit ⊕ Unit ⊕ Unit ⊕ (Fin 5 × Fin w)

abbrev Row (w m g : ℕ) := Header w ⊕ (Bool × (Position w ⊕ RecordWires m g))
abbrev Array (S w m g : ℕ) := Fin S × Row w m g

variable {n W S w m g : ℕ} {σ V : Type}

def header (w : ℕ) (on used : Bit) (offset slots count den address : ℕ) : Bits (Header w) :=
  Sum.elim (fun _ => 1) (Sum.elim (fun _ => on) (Sum.elim (fun _ => used)
    (fun i => digits w (![offset, slots, count, den, address] i.1) i.2)))

def electron (w i : ℕ) : Bits (Position w) :=
  Sum.elim (fun _ => 1) (Sum.elim 0 (Sum.elim (digits w i) 0))

def metadata (src : σ → Bits (Position w)) : Option (Fin n ⊕ σ) → Bits (Position w)
  | none => 0
  | some (.inl i) => electron w i.val
  | some (.inr a) => src a

abbrev I (pack : (Fin n ⊕ σ) → V) (e : Fin W ↪ V) :=
  {i : Fin n // pack (.inl i) ∈ Set.range e}

abbrev State (pack : (Fin n ⊕ σ) → V) (e : Fin W ↪ V) (m g : ℕ) :=
  I pack e → Record m g

variable (pack : (Fin n ⊕ σ) → V) (decode : V → Bool → Option (Fin n ⊕ σ))
  (e : Fin W ↪ V) (index : V → ℕ) (src : σ → Bits (Position w))

def payload (x : State pack e m g) :
    Option (Fin n ⊕ σ) → Bits (RecordWires m g)
  | some (.inl i) => if h : pack (.inl i) ∈ Set.range e then recordCode m g (x ⟨i,h⟩) else 0
  | _ => 0

def occupied (on : Bit) (slots den : ℕ) (x : State pack e m g)
    (j : Fin W) : Bits (Row w m g) :=
  Sum.elim (header w on 1 j.val slots W den (index (e j))) fun q =>
    Sum.elim (metadata src (decode (e j) q.1))
      (payload pack e x (decode (e j) q.1)) q.2

def row (on : Bit) (slots den : ℕ) (x : State pack e m g) (j : ℕ) : Bits (Row w m g) :=
  if j < slots then
    if h : j < W then occupied pack decode e index src on slots den x ⟨j,h⟩
    else Sum.elim (header w on 0 j slots W den 0) 0
  else 0

def store (S : ℕ) (on : Bit) (slots den : ℕ) (x : State pack e m g) :
    Bits (Array S w m g) := fun q => row pack decode e index src on slots den x q.1.val q.2

theorem row_occupied (on : Bit) {slots : ℕ} (hslots : W ≤ slots) (den : ℕ)
    (x : State pack e m g) (j : Fin W) :
    row pack decode e index src on slots den x j.val =
      occupied pack decode e index src on slots den x j := by
  rw [row, ite_eq_left (j.isLt.trans_le hslots), dite_eq_left j.isLt]

theorem read_electron (S : ℕ) (on : Bit) {slots : ℕ} (hslots : W ≤ slots) (hS : slots ≤ S)
    (den : ℕ) (x : State pack e m g) (i : I pack e) (j : Fin W) (r : Bool)
    (hd : decode (e j) r = some (.inl i.val)) (k : RecordWires m g) :
    store pack decode e index src S on slots den x
      (Fin.castLE (hslots.trans hS) j, .inr (r, .inr k)) = recordCode m g (x i) k := by
  change row pack decode e index src on slots den x j.val (.inr (r, .inr k)) = _
  rw [row_occupied _ _ _ _ _ _ hslots]
  change payload pack e x (decode (e j) r) k = _
  rw [hd, payload, dite_eq_left i.property]

/-- Every electronic label must have a physical position. No hypothesis
is needed on the source words for injectivity in the electron data. -/
def embedding (on : Bit) {slots : ℕ} (hslots : W ≤ slots) (hS : slots ≤ S)
    (den m g : ℕ) (hd : ∀ i, ∃ r, decode (pack (.inl i)) r = some (.inl i)) :
    State pack e m g ↪ Bits (Array S w m g) where
  toFun := store pack decode e index src S on slots den
  inj' := by
    intro x y h
    funext i
    apply (recordCode m g).injective
    funext k
    obtain ⟨j,hj⟩ := i.property
    obtain ⟨r,hr⟩ := hd i.val
    rw [← hj] at hr
    rw [← read_electron pack decode e index src S on hslots hS den x i j r hr,
      ← read_electron pack decode e index src S on hslots hS den y i j r hr, h]

theorem header_count (w : ℕ) : Fintype.card (Header w) = 3 + 5 * w := by
  simp [Header]
  omega

theorem position_count (w : ℕ) : Fintype.card (Position w) = 5 + 6 * w := by
  simp [Position, Signed]
  omega

theorem row_count (w m g : ℕ) : Fintype.card (Row w m g) =
    13 + 17 * w + 2 * (3 * Nat.clog 2 (2*m+1) + Nat.clog 2 g) := by
  change Fintype.card (Header w ⊕ (Bool × (Position w ⊕ RecordWires m g))) = _
  rw [Fintype.card_sum, header_count, Fintype.card_prod, Fintype.card_bool, Fintype.card_sum,
    position_count, card_recordWires]
  omega

end CoulombDynamics.Partition.Window
