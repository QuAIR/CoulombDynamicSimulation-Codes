module

public import CoulombDynamics.Partition.WidthCache

/-!
# A finite bottom-up table for recursively allocated scratch space

A table instruction either writes zero or adds the local reservation
to two copies of the forward extent and one inverse extent. Its two
source addresses point into the preceding table. The instructions
depend on the root width, the order and the level, independently of
the table contents. Unreachable entries are harmless.
-/

@[expose] public section

namespace CoulombDynamics.Partition.WidthCache

open Schedule

variable {Q S f i x d warm D : ℕ}

abbrev Cell (D : ℕ) := Fin (D+1) × Fin (D+1) × Fin 4

def capacity (D : ℕ) := (D+1) * ((D+1) * 4)

def number (D : ℕ) : Cell D ≃ Fin (capacity D) :=
  (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv

def clamp (D n : ℕ) : Fin (D+1) := ⟨min D n, by omega⟩

def location (Q S D f i x : ℕ) : Cell D :=
  (clamp D f,clamp D i,clamp 3 (x - center Q S f i))

def width (Q S : ℕ) (u : Cell D) :=
  min S (max 1 (center Q S u.1.val u.2.1.val + u.2.2.val))

theorem width_bounds (Q : ℕ) (hs : 0 < S) (u : Cell D) :
    0 < width Q S u ∧ width Q S u ≤ S := by
  unfold width
  omega

theorem Fits.width_eq (h : Fits Q S f i x) (hQ : 128 ≤ Q) (hd : f+i ≤ D) :
    width Q S (location Q S D f i x) = x := by
  obtain ⟨hl,hu⟩ := h.radius hQ
  have hp := h.positive
  have hs := h.root
  simp only [width,location,clamp,min_eq_right (by omega : f ≤ D),min_eq_right (by omega : i ≤ D)]
  omega

abbrev Index (D : ℕ) := Fin (capacity D)
abbrev Sheet (D : ℕ) := Vector ℕ (capacity D)

inductive Request (D : ℕ) where
  | zero
  | add (warm width : ℕ) (forward inverse : Index D)

abbrev Layer (D : ℕ) := Vector (Request D) (capacity D)

def request (Q S warm : ℕ) (u : Cell D) : Request D :=
  let x := width Q S u
  if warm = 0 ∧ x < Q^3 then .zero
  else .add warm x
    (number D (location Q S D (count warm u.1.val) u.2.1.val (nextF Q warm x)))
    (number D (location Q S D u.1.val (count warm u.2.1.val) (nextI Q warm x)))

def layer (Q S D warm : ℕ) : Layer D :=
  Vector.ofFn fun j => request Q S warm ((number D).symm j)

def script (Q S D : ℕ) : ℕ → ℕ → List (Layer D)
  | 0, _ => []
  | d+1, warm => script Q S D d (warm-1) ++ [layer Q S D warm]

/-- A local extent depends on the remaining full-width stages and the
current width. It does not recurse into either child. -/
abbrev Fee := ℕ → ℕ → ℕ

def execute (fee : Fee) (old : Sheet D) : Request D → ℕ
  | .zero => 0
  | .add w x p q => fee w x + 2*old[p.val] + old[q.val]

def update (fee : Fee) (old : Sheet D) (l : Layer D) : Sheet D :=
  Vector.ofFn fun j => execute fee old l[j.val]

def run (fee : Fee) (Q S D d warm : ℕ) : Sheet D :=
  (script Q S D d warm).foldl (update fee) (Vector.replicate (capacity D) 0)

def read (old : Sheet D) (u : Cell D) : ℕ :=
  old[(number D u).val]

/-- The reference recurrence with both children evaluated recursively. -/
def recursive (fee : Fee) (Q : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | d+1, warm, x =>
    if warm = 0 ∧ x < Q^3 then 0
    else fee warm x + 2*recursive fee Q d (warm-1) (nextF Q warm x) +
      recursive fee Q d (warm-1) (nextI Q warm x)

theorem read_update (fee : Fee) (t : Sheet D) (u : Cell D) (Q S warm : ℕ) :
    read (update fee t (layer Q S D warm)) u = execute fee t (request Q S warm u) := by
  simp only [read,update,layer,Vector.getElem_ofFn,Fin.eta,Equiv.symm_apply_apply]

theorem read_succ (fee : Fee) (Q S D d warm : ℕ) (u : Cell D) :
    read (run fee Q S D (d+1) warm) u =
    execute fee (run fee Q S D d (warm-1)) (request Q S warm u) := by
  rw [run,script,List.foldl_append,List.foldl_cons,List.foldl_nil,read_update]
  rfl

theorem read_eq (fee : Fee) (hQ : 128 ≤ Q) (h : Fits Q S f i x)
    (hd : f+i+d ≤ D) (warm : ℕ) :
    read (run fee Q S D d warm) (location Q S D f i x) = recursive fee Q d warm x := by
  induction d generalizing warm f i x with
  | zero => simp [run,script,read,recursive]
  | succ d ih =>
    rw [read_succ,request,h.width_eq hQ (by omega : f+i ≤ D),recursive]
    dsimp only
    split
    · rfl
    have hf := ih (h.nextF hQ warm) (by have := count_le warm f; omega) (warm-1)
    have hi := ih (h.nextI hQ warm) (by have := count_le warm i; omega) (warm-1)
    rw [← hf,← hi]
    simp only [read,execute,location,clamp,min_eq_right (by omega : f ≤ D),
      min_eq_right (by omega : i ≤ D)]

/-- This lookup uses an explicit vector at each level. -/
def cached (fee : Fee) (Q S d warm : ℕ) : ℕ :=
  read (run fee Q S d d warm) (location Q S d 0 0 S)

theorem cached_eq (fee : Fee) (hQ : 128 ≤ Q) (hs : 0 < S) (d warm : ℕ) :
    cached fee Q S d warm = recursive fee Q d warm S :=
  read_eq fee hQ (Fits.start Q hs) (by omega) warm

end CoulombDynamics.Partition.WidthCache
