module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Partition.Transit
public import CoulombDynamics.Partition.Dock

/-!
# Wire placement for the transfer of partially addressed arrays

The even tag is formed by wiring the supplied one-based address one
place higher. The low bit and all unused rows start at zero.
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.Transit

open Execution Workspace Workspace.Routing Workspace.Borrow
open scoped Classical
set_option synthInstance.maxSize 2048

variable {S T I : Type} {k w : ℕ}

abbrev Ports (S T I : Type) (w : ℕ) := (S × Fin w) ⊕ (S × I) ⊕ (T × I)
abbrev Wires (S T I : Type) (k w : ℕ) := Ports S T I w ⊕ Exchange.Wires k w I

def ports (w : ℕ) (x : S → ℕ) (p : S → Bits I) (q : T → Bits I) : Bits (Ports S T I w) :=
  triple (Function.uncurry (digits w ∘ x)) (Function.uncurry p) (Function.uncurry q)

theorem shift (x : ℕ) (j : Fin w) : digits (w+1) (2*x) j.succ = digits w x j := by
  apply Fin.ext
  rw [digit,digit,Fin.val_succ,pow_succ',← Nat.div_div_eq_div_mul,
    Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

theorem even_zero (x : ℕ) : digits (w+1) (2*x) 0 = 0 := by
  apply Fin.ext
  rw [digit]
  simp

variable (e : (S ⊕ T) ↪ Index (k+1))

def slot : Ports S T I w ↪ Exchange.Wires k w I where
  toFun
    | .inl (s,i) => .inl (e (.inl s),.inl i.succ)
    | .inr (.inl (s,i)) => .inl (e (.inl s),.inr i)
    | .inr (.inr (t,i)) => .inl (e (.inr t),.inr i)
  inj' := by
    rintro (⟨s,i⟩|⟨s,i⟩|⟨s,i⟩) (⟨t,j⟩|⟨t,j⟩|⟨t,j⟩) h <;> simp_all

variable (addr : T → ℕ) (x : S → ℕ) (p : S → Bits I) (q : T → Bits I)

def contents (w : ℕ) :=
  Exchange.input w (tags e addr x) (expand e p q)

def literal (w : ℕ) (I : Type) :=
  contents e addr 0 (0 : S → Bits I) 0 w

theorem slot_read :
    contents e addr x p q w ∘ slot e = ports w x p q := by
  funext i
  rcases i with ⟨s,j⟩|⟨s,j⟩|⟨t,j⟩
  · change digits (w+1) (tags e addr x (e (.inl s))) j.succ = digits w (x s) j
    rw [source_tag,shift]
  · change expand e p q (e (.inl s)) j = p s j
    rw [expand_on]; rfl
  change expand e p q (e (.inr t)) j = q t j
  rw [expand_on]; rfl

theorem literal_zero : literal e addr w I ∘ slot e = 0 := by
  rw [literal,slot_read]
  funext i
  rcases i with ⟨s,j⟩|⟨s,j⟩|⟨t,j⟩
  · change digits _ 0 j = _
    rw [digits_zero]; rfl
  · rfl
  · rfl

theorem outside (i : Exchange.Wires k w I) (h : i ∉ Set.range (slot e)) :
    contents e addr x p q w i = literal e addr w I i := by
  rcases i with ⟨r,j|j⟩|i
  · change digits (w+1) (tags e addr x r) j = digits (w+1) (tags e addr 0 r) j
    rcases cases_cell e r with hr|⟨s,rfl⟩|⟨t,rfl⟩
    · rw [tags,tags,expand_off _ _ _ hr,expand_off _ _ _ hr]
    · rw [source_tag,source_tag]
      cases j using Fin.cases with
      | zero => rw [even_zero,even_zero]
      | succ j => exact False.elim (h ⟨.inl (s,j),rfl⟩)
    rw [target_tag,target_tag]
  · change expand e p q r j = expand e (0 : S → Bits I) 0 r j
    rcases cases_cell e r with hr|⟨s,rfl⟩|⟨t,rfl⟩
    · rw [expand_off _ _ _ hr,expand_off _ _ _ hr]
    · exact False.elim (h ⟨.inr (.inl (s,j)),rfl⟩)
    exact False.elim (h ⟨.inr (.inr (t,j)),rfl⟩)
  · rfl

variable [Fintype S] [Address S] [Fintype T] [Address T] [Fintype I] [Address I] [DecidableEq S] [DecidableEq T] [DecidableEq I]

def stage (w : ℕ) (I : Type) [Fintype I] [Address I] : Code (Wires S T I k w) :=
  Dock.openBank (slot e) (literal e addr w I)

theorem stage_moves :
    Moves (stage e addr w I) (Sum.elim (ports w x p q) 0)
      (Sum.elim 0 (contents e addr x p q w)) :=
  Dock.moves _ _ _ _ (literal_zero e addr) (slot_read e addr x p q) (outside e addr x p q)

def device (w : ℕ) (I : Type) [Fintype I] [Address I] : Code (Wires S T I k w) :=
  stage e addr w I ++ Code.onWires Function.Embedding.inr (Exchange.apply k w I) ++
    Code.inverse (stage e addr w I)

theorem moves (ha : Function.Injective addr) (hw : ∀ t, addr t + 1 < 2^w)
    {u : S → Bits I} {v : T → Bits I} (h : Match addr x p u q v) :
    Moves (device e addr w I) (Sum.elim (ports w x p q) 0) (Sum.elim (ports w x u v) 0) := by
  refine ((stage_moves e addr x p q).append ?_).append (stage_moves e addr x u v).inverse
  apply Moves.onWires
  · have he := Exchange.moves (tags e addr x) (tags_lt e h hw) (expand e p q)
    rw [route e ha h] at he
    exact he
  rw [rest_eq_iff]
  rintro (j|j) hj
  · rfl
  exact False.elim (hj ⟨j,rfl⟩)

end CoulombDynamics.Partition.Transit
