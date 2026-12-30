module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Workspace.Borrow.Scores
public import CoulombDynamics.Execution.Relabel

/-!
# Computing a row of immutable controls around a clean call

The control row may be entangled with the records. Only the ideal target
is used to justify undoing the counters.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Borrow

open Execution Matrix
set_option synthInstance.maxSize 8192

variable {W U α β D X Y I V A : Type} {n m w : ℕ}

theorem sandwich_clean [Fintype W] [DecidableEq W] [Fintype α] [DecidableEq α]
    {e f : α ↪ Bits W} {p q : Program W} {S : (α → ℂ) → Prop}
    {T : Matrix α α ℂ} {η : ℝ}
    (hp : ∀ x, Sends p (e x) (f x)) (hq : Clean f S q T η) :
    Clean e S (sandwich p q) T η := by
  have he : Program.eval p * encode e = encode f := by
    apply on_basis
    intro x
    rw [← mulVec_mulVec,encode_ket,encode_ket]
    exact hp x
  intro ψ hψ
  rw [Execution.residual,sandwich_error]
  have hh (φ : α → ℂ) : Program.eval p *ᵥ (encode e *ᵥ φ) = encode f *ᵥ φ := by
    rw [mulVec_mulVec,he]
  rw [hh,hh]
  exact hq ψ hψ

def addControls (r : β ↪ Bits X) (y : β → Bits Y) : β ↪ Bits (X ⊕ Y) where
  toFun z := Sum.elim (r z) (y z)
  inj' _ _ h := r.injective (funext fun j => congrFun h (.inl j))

abbrev Aux (I : Type) (m w : ℕ) (A : Type) := Scores I w ⊕ ScoreScratch m w ⊕ A

def counterAt (n : ℕ) (D I X A : Type) (m w : ℕ) :
    ScoreWires I X m w ↪ Wires n D (X ⊕ Aux I m w A) where
  toFun
    | .inl x => .inr (.inl x)
    | .inr (.inl i) => .inr (.inr (.inl i))
    | .inr (.inr j) => .inr (.inr (.inr (.inl j)))
  inj' := by rintro (i|i|i) (j|j|j) h <;> simp_all

def moreAt (n : ℕ) (D I X A : Type) (m w : ℕ) :
    Wires n D ((X ⊕ Scores I w) ⊕ A) ↪ Wires n D (X ⊕ Aux I m w A) where
  toFun
    | .inl i => .inl i
    | .inr (.inl (.inl x)) => .inr (.inl x)
    | .inr (.inl (.inr i)) => .inr (.inr (.inl i))
    | .inr (.inr a) => .inr (.inr (.inr (.inr a)))
  inj' := by rintro (i|(i|i)|i) (j|(j|j)|j) h <;> simp_all

variable [Fintype X] [DecidableEq X] [Fintype I] [Address I] [DecidableEq I] [Fintype V] [Address V]
  (s : I → V → Routing.Guard X m)

def enriched (w : ℕ) (r : β ↪ Bits X) : β ↪ Bits (X ⊕ Scores I w) :=
  addControls r (fun z => Function.uncurry (loadWord s w (r z)))

def mark (n : ℕ) (D A : Type) (w : ℕ) := Code.onWires (counterAt n D I X A m w) (countAll s w)

def markedCall (w : ℕ) (q : Program (Wires n D ((X ⊕ Scores I w) ⊕ A))) :=
  sandwich (Code.compile (mark s n D A w)) (Program.onWires (moreAt n D I X A m w) q)

omit [DecidableEq I] in
theorem markedCall_length (w : ℕ) (q : Program (Wires n D ((X ⊕ Scores I w) ⊕ A))) :
    (markedCall s w q).length ≤
      2 * (Fintype.card I * (Fintype.card V * Routing.tickCost m w)) + q.length := by
  rw [markedCall,sandwich_length,Program.length_onWires,Code.length_compile,
    mark,Code.length_onWires]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (countAll_length s w)) _

variable [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D]
  (c : α ↪ Bits D) (r : β ↪ Bits X)

theorem mark_moves (w : ℕ) (x : Fin n → α) (z : β) :
    Moves (mark s n D A w)
      (seeded (Aux I m w A) c r (fun _ => Equiv.refl (Fin n)) (x,z))
      (extendBits (moreAt n D I X A m w)
        (seeded A c (enriched s w r) (fun _ => Equiv.refl (Fin n)) (x,z))) := by
  let t := seeded A c (enriched s w r) (fun _ => Equiv.refl (Fin n)) (x,z)
  let y : Bits (Wires n D (X ⊕ Aux I m w A)) :=
    Sum.elim (records n c x) (triple (r z) (Function.uncurry (loadWord s w (r z))) 0)
  have he : extendBits (moreAt n D I X A m w) t = y := by
    apply bits_ext (moreAt n D I X A m w)
    · rw [extendBits_comp]
      funext i
      rcases i with i|(i|i)|i <;> rfl
    rw [rest_extendBits]
    funext i
    obtain ⟨i,hi⟩ := i
    rcases i with i|i|i|i
    · exact False.elim (hi ⟨.inl i,rfl⟩)
    · exact False.elim (hi ⟨.inr (.inl (.inl i)),rfl⟩)
    · exact False.elim (hi ⟨.inr (.inl (.inr i)),rfl⟩)
    rfl
  rw [he]
  apply Moves.onWires
  · convert countAll_moves s w (r z) using 1 <;> funext i <;> rcases i with i|i|i <;> rfl
  rw [rest_eq_iff]
  rintro (i|i|i|i) hi
  · rfl
  · rfl
  · exact False.elim (hi ⟨.inr (.inl i),rfl⟩)
  rfl

theorem markedCall_clean [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {S : (((Fin n → α) × β) → ℂ) → Prop}
    {q : Program (Wires n D ((X ⊕ Scores I w) ⊕ A))}
    {T : Matrix ((Fin n → α) × β) ((Fin n → α) × β) ℂ} {η : ℝ}
    (hq : Clean (seeded A c (enriched s w r) (fun _ => Equiv.refl (Fin n))) S q T η) :
    Clean (seeded (Aux I m w A) c r (fun _ => Equiv.refl (Fin n))) S (markedCall s w q) T η :=
  sandwich_clean
    (f := (seeded A c (enriched s w r) (fun _ => Equiv.refl (Fin n))).trans
      (extendBits (moreAt n D I X A m w)))
    (fun ⟨x,z⟩ => mark_moves (A:=A) s c r w x z) (hq.onWires (moreAt n D I X A m w))

end CoulombDynamics.Workspace.Borrow
