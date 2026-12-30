module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Workspace.Borrow.Qualified

/-!
# One score pass and one borrowed call, on a static ancilla budget

The child sees the active pair prefix and the possible final single
electron. Its clean wires are supplied by the promised idle suffix.
The additional physical scratch size is independent of the child size.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Borrow

open Execution Matrix
open scoped Matrix.Norms.L2Operator
set_option synthInstance.maxSize 65536
set_option maxHeartbeats 1200000

variable {n k h u a w t m : ℕ} {D X I V R A β α : Type}

def growAt (n : ℕ) (D X : Type) (i : A ↪ R) :
    Wires n D (X ⊕ A) ↪ Wires n D (X ⊕ R) :=
  moreWork n D (Function.Embedding.sumMap (Function.Embedding.refl X) i)

theorem grow_seed (c : α ↪ Bits D) (r : β ↪ Bits X) (n : ℕ) (i : A ↪ R) :
    (seeded A c r (fun _ => Equiv.refl (Fin n))).trans (extendBits (growAt n D X i)) =
      seeded R c r (fun _ => Equiv.refl (Fin n)) := by
  apply Function.Embedding.ext
  intro y
  apply bits_ext (growAt n D X i)
  · rw [Function.Embedding.trans_apply,extendBits_comp]
    funext j
    rcases j with j|j|j <;> rfl
  rw [Function.Embedding.trans_apply,rest_extendBits]
  funext j
  obtain ⟨j,hj⟩ := j
  rcases j with j|j|j
  · exact False.elim (hj ⟨.inl j,rfl⟩)
  · exact False.elim (hj ⟨.inr (.inl j),rfl⟩)
  rfl

abbrev MeterPool (I : Type) (m t w a : ℕ) := Aux I m w (FrontPool t w a)
abbrev MeterBus (n u : ℕ) (D X I : Type) (w : ℕ) := LocalBus (FrontRows n u) D (X ⊕ Scores I w)

def meterBudget (b m t w a : ℕ) := b*w +
  ((24*w^2+133*w+12+(m+2))+(Routing.partitionMemory t w+(a+1)))

theorem meterBound [Fintype I] [Address I] {b : ℕ} (hb : Fintype.card I ≤ b) (m t w a : ℕ) :
    Fintype.card (MeterPool I m t w a) ≤ meterBudget b m t w a := by
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_sum,
    Fintype.card_sum (α:=Routing.Scratch t w) (β:=Fin (a+1)),Fintype.card_fin]
  exact Nat.add_le_add (Nat.mul_le_mul_right w hb) (Nat.add_le_add (scoreScratch_bound _ _)
    (Nat.add_le_add_right (Routing.scratch_size _ _) _))

def position (A : Type) [Fintype A] [Address A] (t : ℕ) (ht : Fintype.card A ≤ t) : A ↪ Fin t :=
  (Address.number _).toEmbedding.trans (Fin.castLEEmb ht)

variable [Fintype X] [DecidableEq X] [Fintype I] [Address I] [DecidableEq I] [Fintype V] [Address V]
  [Fintype D] [Address D] [DecidableEq D]
  (count : I → V → Routing.Guard X m)
  (move : Fin (n/2) → Routing.Guard (X ⊕ Scores I w) t)
  (e : Fin a ≃ D) (d : Fin a)
  (hh : h ≤ n/2) (hu : u ≤ n/2) (hs : h+u ≤ n/2)
  (v : R ↪ Fin h)

def metered (q : Program (MeterBus n u D X I w ⊕ R)) :=
  markedCall count w (call (completePairs n) (lastPairs hh) e (frontRows hu)
    (frontRows_apart hh hu hs) d v move w q)

def meterCost (n h N b m t w a : ℕ) :=
  2*(b*(N*Routing.tickCost m w)) + callOverhead (n/2) h t w a

omit [DecidableEq D] in
theorem metered_length (q : Program (MeterBus n u D X I w ⊕ R)) :
    (metered count move e d hh hu hs v q).length ≤
      meterCost n h (Fintype.card V) (Fintype.card I) m t w a + q.length := by
  unfold metered
  exact (markedCall_length _ _ _).trans ((Nat.add_le_add_left (call_length ..) _).trans_eq
    (Nat.add_assoc _ _ _).symm)

variable [Fintype R] [DecidableEq R] [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  (c : α ↪ Bits D) (r : β ↪ Bits X)

theorem metered_clean (hw : n/2 < 2^w) (hk : 2*k ≤ n) (hl : h+u ≤ k)
    (hm : ∀ z, Routing.loadOf move (enriched count w r z) ≤ u)
    {U : β → Matrix (Fin n → α) (Fin n → α) ℂ}
    {F : β → Matrix (FrontRows n u → α) (FrontRows n u → α) ℂ}
    (hf : ∀ z, Localizes ((frontRows hu).trans
      (liftPairs (completePairs n) (arrangement (enriched count w r) D move hw z)).toEmbedding)
      (F z) (U z))
    {q : Program (MeterBus n u D X I w ⊕ R)} {η : ℝ}
    (hq : ‖Program.eval q * encode ((visible (FrontRows n u) c (enriched count w r)).trans
        (pad _ R)) - encode ((visible (FrontRows n u) c (enriched count w r)).trans
        (pad _ R)) * blockDiagonal F‖ ≤ η) :
    Clean (seeded (MeterPool I m t w a) c r (fun _ => Equiv.refl (Fin n)))
      (SeedPaired (pairs (2*(n/2-k)) (show 2*(n/2-k)+2*k ≤ n by omega)))
      (metered count move e d hh hu hs v q) (blockDiagonal U) η := by
  apply markedCall_clean
  exact call_clean _ _ _ _ _ _ _ _ _ _ _ hw
    (covered_suffix D (enriched count w r) move hw hk hh hl hm) hf hq

end CoulombDynamics.Workspace.Borrow
