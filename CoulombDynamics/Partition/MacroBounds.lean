module

public import CoulombDynamics.Partition.MacroNumerical

/-!
# Size of all three candidate calls before a branch is selected

A selector uses two bits for its constructor at each node. A jump also
has four bounded integers and one orientation bit. The bounds apply to
both siblings, even if the current cursor selects neither one.
-/

@[expose] public section
noncomputable section

namespace CoulombDynamics.Partition

open Execution Macro ColorWord CoulombDynamics.Uniform
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

namespace Macro.Selector

def targets : Selector → ℕ
  | .segment => 0
  | .jump .. => 1
  | .fork x y => x.targets + y.targets

def bits (b : ℕ) : Selector → ℕ
  | .segment => 2
  | .jump .. => 2+(4*b+1)
  | .fork x y => 2 + x.bits b + y.bits b

def All (P : Job → Prop) : Selector → Prop
  | .segment => True
  | .jump x _ => P x
  | .fork x y => x.All P ∧ y.All P

def Fits (b : ℕ) (j : Job) : Prop :=
  j.warm < 2^b ∧ j.slots < 2^b ∧ j.data < 2^b ∧ j.scratch < 2^b

theorem targets_triple (x y z : Job) : (triple x y z).targets = 3 := rfl

theorem targets_flip (s : Selector) : s.flip.targets = s.targets := by
  induction s with
  | segment | jump => rfl
  | fork x y hx hy => rw [flip,targets,hx,hy,targets,Nat.add_comm]

theorem targets_turn (s : Selector) (rev : Bool) : (s.turn rev).targets = s.targets := by
  cases rev
  · rfl
  exact targets_flip s

theorem bits_eq (s : Selector) (b : ℕ) :
    s.bits b = 2*s.count + s.targets*(4*b+1) := by
  induction s with
  | segment | jump => simp [bits,count,targets]
  | fork x y hx hy =>
    rw [bits,hx,hy,count,targets,Nat.add_mul]
    omega

theorem all_shape (P : Job → Prop) (p : Plan) :
    (shape p).All P ↔ p.Guard P := by
  induction p with
  | block | call => rfl
  | append x y hx hy => exact and_congr hx hy

end Macro.Selector

namespace Window.Driver

variable {N Q P H m g w S k d limit : ℕ} {leaf : Overhead}
    (C : Driver leaf N Q P H m g w) (u : Overhead)

def selectorBits (u : Overhead) : Overhead := 2*37 + 3*(4*wordBits u+1)

theorem targets_le (d : ℕ) (j : Job) :
    (C.selector d j).targets ≤ 3 := by
  unfold selector
  split
  · split
    · exact Nat.zero_le _
    exact le_rfl
  exact Nat.zero_le _

theorem selectorBits_le (d : ℕ) (j : Job) (rev : Bool) :
    ((C.selector d j).turn rev).bits (wordBits u H) ≤ selectorBits u H := by
  rw [Selector.bits_eq,Selector.targets_turn,C.count_eq]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (C.fixed_nodes d j rev))
    (Nat.mul_le_mul_right _ (C.targets_le d j))

theorem job_fits {j : Job} (hs : S ≤ 2*N) (h : C.Inside d (rangeLimit u H S w m g) j) :
    Selector.Fits (wordBits u H) j := by
  have hb : wordBits u H = H + 3 + portBits u H + pcBits u H := rfl
  have he := (C.port_range u hs).trans_le
    (Nat.pow_le_pow_right (by decide) (by omega : portBits u H ≤ wordBits u H))
  have hw := h.1.warm
  have hd := h.1.separated
  have ht := h.2
  exact ⟨lt_of_le_of_lt (show j.warm ≤ wordBits u H by omega) Nat.lt_two_pow_self,
    (C.slots_le h.1.capacity).trans_lt (Nat.pow_lt_pow_right (by decide) (by omega)),
    by omega,by omega⟩

theorem selector_fits {f : Macro.Frame} (hs : S ≤ 2*N)
    (hf : C.FrameSafe (rangeLimit u H S w m g) k f) :
    ((C.selector f.level f.request.job).turn f.request.rev).All (Selector.Fits (wordBits u H)) := by
  have hu := C.fixed_inside hf.1 hf.2.1 f.request.rev
  rw [selector_eq,← Selector.shape_turn,Selector.all_shape]
  exact hu.mono (fun _ h => C.job_fits u hs h)

end Window.Driver
end CoulombDynamics.Partition