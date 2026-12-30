module

public import CoulombDynamics.Execution.Printable

/-!
# Tracking printable source instructions through physical gate lists
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Execution

open Model Matrix

variable {W U : Type} {u w : ℕ} {p q : Program W}

def Program.Printable (w : ℕ) (p : Program W) : Prop :=
  ∀ g ∈ p, ∃ a : Instruction W, a.gate = g ∧ Pulse.Printable w a.pulse

theorem Code.Printable.compile {p : Code W} (hp : Printable w p) :
    Program.Printable w (Code.compile p) := by
  intro g hg
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hg
  exact ⟨a,rfl,hp _ ha⟩

namespace Program.Printable

theorem sourced (hp : Printable w p) : Sourced p := by
  intro g hg
  obtain ⟨a,ha,_⟩ := hp g hg
  exact ⟨a,ha⟩

theorem mono (hp : Printable u p) (hu : u ≤ w) : Printable w p := by
  intro g hg
  obtain ⟨a,rfl,h⟩ := hp g hg
  exact ⟨a,rfl,h.mono hu⟩

@[simp] theorem nil : Printable w ([] : Program W) := by simp [Printable]

theorem append (hp : Printable w p) (hq : Printable w q) : Printable w (p++q) := by
  intro g hg
  exact (List.mem_append.mp hg).elim (hp g) (hq g)

theorem inverse (hp : Printable w p) : Printable w (Program.inverse p) := by
  intro g hg
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hg
  obtain ⟨a,rfl,ha⟩ := hp _ (List.mem_reverse.mp hu)
  exact ⟨a.inverse,a.inverse_gate,by rw [Instruction.inverse_pulse]; exact ha.inverse⟩

theorem onWires (hp : Printable w p) (e : W ↪ U) : Printable w (Program.onWires e p) := by
  intro g hg
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hg
  obtain ⟨a,rfl,ha⟩ := hp _ hu
  exact ⟨a.map e,a.gate_map e,by rwa [Instruction.map_pulse]⟩

theorem flatMap {ι : Type} (l : List ι) {f : ι → Program W} (h : ∀ i, Printable w (f i)) :
    Printable w (l.flatMap f) := by
  intro g hg
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hg
  exact h i g hi

theorem code (h : Printable w p) : ∃ q : Code W, Code.compile q = p ∧ Code.Printable w q := by
  induction p with
  | nil => exact ⟨[],rfl,.nil⟩
  | cons g p ih =>
    obtain ⟨a,rfl,ha⟩ := h g List.mem_cons_self
    obtain ⟨q,rfl,hq⟩ := ih (fun u hu => h u (List.mem_cons_of_mem _ hu))
    exact ⟨a::q,rfl,.cons ha hq⟩

end Program.Printable

end CoulombDynamics.Execution
