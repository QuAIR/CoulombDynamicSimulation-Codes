module

public import CoulombDynamics.Workspace.Borrow.RowMatch

/-!
# The two contributions to a window header

The stream fills original addresses and static positions. A second pass
writes interval descriptors using the load counters already computed for
the rejection test.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Borrow

open Execution CoulombDynamics.Partition
set_option synthInstance.maxSize 16384

variable {n W S w m g N : ℕ} {σ V X : Type}

def guideAt (S w m g : ℕ) : Guide S w ↪ Window.Array S w m g where
  toFun
    | (i,.inl h) => (i,.inl h)
    | (i,.inr (b,p)) => (i,.inr (b,.inl p))
  inj' := by
    rintro ⟨i,h|⟨b,p⟩⟩ ⟨j,h'|⟨b',p'⟩⟩ he <;> simp_all

def dataAt (S w m g : ℕ) : Places S × RecordWires m g ↪ Window.Array S w m g where
  toFun p := (p.1.1,.inr (p.1.2,.inr p.2))
  inj' := by rintro ⟨⟨i,b⟩,p⟩ ⟨⟨j,c⟩,q⟩ he; simp_all

theorem apart_data_guide : Apart (dataAt S w m g) (guideAt S w m g) := by
  rintro ⟨⟨i,b⟩,p⟩ ⟨j,h|⟨c,q⟩⟩ he <;> simp [dataAt,guideAt] at he

def staticInfo (P : Packing (Fin n ⊕ σ) V) (src : σ → Bits (Window.Position w))
    (v : V) (a : ℕ) : Bits (Info w) :=
  Sum.elim (Sum.elim 0 (Sum.elim 0 (Sum.elim 1
    (fun i => if i.1 = 4 then digits w a i.2 else 0))))
    fun i => Window.metadata src (P.decode v i.1) i.2

def descriptors (w j slots count den : ℕ) : Bits (Info w) :=
  if j < slots then Sum.elim (Window.header w 1 0 j slots count den 0) 0 else 0

variable (P : Packing (Fin n ⊕ σ) V) (src : σ → Bits (Window.Position w))
  (e : Fin W ↪ V) (index : V → ℕ)
  {slots : ℕ} (hs : W ≤ slots) (den : ℕ) (x : Window.State P.label e m g)

def guidance (e : Fin W ↪ V) (index : V → ℕ) (slots den : ℕ) : Bits (Guide S w) :=
  fun i =>
    (if h : i.1.val < W then
        staticInfo P src (e ⟨i.1.val,h⟩) (index (e ⟨i.1.val,h⟩)) i.2
      else 0) + descriptors w i.1.val slots W den i.2

include hs in
theorem store_guidance :
    Window.store P.label P.decode e index src S 1 slots den x ∘ guideAt S w m g =
      guidance P src e index slots den := by
  funext q
  obtain ⟨i,t⟩ := q
  by_cases hi : i.val < W
  · have hsl := hi.trans_le hs
    rcases t with (h|⟨b,p⟩)
    · rcases h with h|h|h|⟨j,k⟩
      · simp [Window.store,Window.row,Window.occupied,guideAt,Window.header,guidance,
          staticInfo,descriptors,hi,hsl]
      · simp [Window.store,Window.row,Window.occupied,guideAt,Window.header,guidance,
          staticInfo,descriptors,hi,hsl]
      · simp [Window.store,Window.row,Window.occupied,guideAt,Window.header,guidance,
          staticInfo,descriptors,hi,hsl]
      fin_cases j <;> simp [Window.store,Window.row,Window.occupied,guideAt,Window.header,guidance,
        staticInfo,descriptors,hi,hsl,Matrix.cons_val]
    simp [Window.store,Window.row,Window.occupied,guideAt,guidance,staticInfo,descriptors,hi,hsl]
  by_cases hsl : i.val < slots <;> rcases t with (h|⟨b,p⟩) <;>
    simp [Window.store,Window.row,guideAt,guidance,descriptors,hi,hsl]

def original (P : Packing (Fin n ⊕ σ) V) (src : σ → Bits (Window.Position w))
    (a : Directory V N) (i : ℕ) : Bits (Info w) :=
  if hi : i < N then staticInfo P src (a.key.symm ⟨i,hi⟩) i else 0

variable [Fintype X] [DecidableEq X] {t : ℕ} (a : Directory V N) (s : V → Routing.Guard X t)

theorem add_descriptors (z : Bits X) (slots : ℕ) :
    (fun i : Guide S w =>
      (Function.uncurry (tableRows S (original P src a) (a.addresses s z))) i +
        descriptors w i.1.val slots (a.addresses s z).length den i.2) =
      guidance P src (a.entry s z) (fun v => (a.key v).val) slots den := by
  funext i
  by_cases hi : i.1.val < (a.addresses s z).length
  · have hn : (a.addresses s z)[i.1.val] < N := a.below s z (List.getElem_mem hi)
    simp only [guidance,Function.uncurry,tableRows,dite_eq_left hi,original,
      dite_eq_left hn,Directory.entry_key]
    rfl
  simp [guidance,Function.uncurry,tableRows,hi]

variable [Fintype σ] (order : σ ≃ Fin (Fintype.card σ))

theorem indexed_guidance (f : Fin W ↪ Packed n σ) (slots den : ℕ) :
    Indexed order f (guidance (consecutive n σ) src f
      (fun v => ((catalog n order).key v).val) slots den : Bits (Guide S w)) where
  used i := by
    by_cases hi : i.val < W <;> by_cases h : i.val < slots <;>
      simp [guidance,occupiedAt,staticInfo,descriptors,Window.header,hi,h]
  key i hi := by
    funext j
    by_cases h : i.val < slots <;>
      simp [guidance,addressAt,staticInfo,descriptors,Window.header,hi,h,Matrix.cons_val]

end CoulombDynamics.Workspace.Borrow
