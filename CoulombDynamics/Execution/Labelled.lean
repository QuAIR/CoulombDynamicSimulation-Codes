module

public import CoulombDynamics.Execution.Tagged

/-!
# Compositional source labels for finite blocks
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Execution

open Model Matrix

namespace Code

variable {W V : Type} {w v : ℕ} {p q : Code W}

structure Labelled (w : ℕ) (p : Code W) where
  tags : List (Tagged W w)
  decode : tags.map Tagged.op = p

namespace Labelled

theorem length (h : Labelled w p) : h.tags.length = p.length := by
  simpa only [List.length_map] using congrArg List.length h.decode

def cast (h : Labelled w p) (he : p = q) : Labelled w q := ⟨h.tags,h.decode.trans he⟩

def mono (h : Labelled w p) (hw : w ≤ v) : Labelled v p :=
  ⟨h.tags.map (fun x => x.mono hw),by rw [List.map_map]; exact h.decode⟩

def nil : Labelled w ([] : Code W) := ⟨[],rfl⟩

def append (h : Labelled w p) (k : Labelled w q) : Labelled w (p++q) :=
  ⟨h.tags++k.tags,by rw [List.map_append,h.decode,k.decode]⟩

def flatMap {I : Type} (l : List I) {f : I → Code W} (h : ∀ i, Labelled w (f i)) :
    Labelled w (l.flatMap f) :=
  ⟨l.flatMap (fun i => (h i).tags),by
    rw [List.map_flatMap]
    exact List.flatMap_congr fun i _ => (h i).decode⟩

def inverse (h : Labelled w p) : Labelled w (Code.inverse p) :=
  ⟨h.tags.reverse.map Tagged.inverse,by
    simp [Code.inverse,← h.decode,List.map_map,Function.comp_def]⟩

def onWires (h : Labelled w p) (e : W ↪ V) : Labelled w (Code.onWires e p) :=
  ⟨h.tags.map (Tagged.map e),by
    simp [Code.onWires,← h.decode,List.map_map,Function.comp_def]⟩

def cons {a : Instruction W} (ha : Pulse.Label w a.pulse)
    (h : Labelled w p) : Labelled w (a :: p) :=
  ⟨⟨a,ha⟩::h.tags,by rw [List.map_cons,h.decode]⟩

def control (h : Labelled w p) (s : Bit) : Labelled (w+1) (Code.control s p) :=
  ⟨h.tags.flatMap (Tagged.control s),by
    simp only [List.map_flatMap,Code.control,← h.decode,List.flatMap_map]
    exact List.flatMap_congr fun a _ => a.op_control s⟩

theorem printable (h : Labelled w p) : Printable w p := by
  rw [← h.decode]
  intro _ hi
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hi
  exact x.label.printable

end Labelled
end Code

namespace Program

variable {W V : Type} {w v : ℕ} {p q : Program W}

structure Labelled (w : ℕ) (p : Program W) where
  tags : List (Tagged W w)
  decode : tags.map Tagged.gate = p

namespace Labelled

theorem length (h : Labelled w p) : h.tags.length = p.length := by
  simpa only [List.length_map] using congrArg List.length h.decode

def cast (h : Labelled w p) (he : p = q) : Labelled w q := ⟨h.tags,h.decode.trans he⟩

def mono (h : Labelled w p) (hw : w ≤ v) : Labelled v p :=
  ⟨h.tags.map (fun x => x.mono hw),by rw [List.map_map]; exact h.decode⟩

def nil : Labelled w ([] : Program W) := ⟨[],rfl⟩

def append (h : Labelled w p) (k : Labelled w q) : Labelled w (p++q) :=
  ⟨h.tags++k.tags,by rw [List.map_append,h.decode,k.decode]⟩

def flatMap {I : Type} (l : List I) {f : I → Program W} (h : ∀ i, Labelled w (f i)) :
    Labelled w (l.flatMap f) :=
  ⟨l.flatMap (fun i => (h i).tags),by
    rw [List.map_flatMap]
    exact List.flatMap_congr fun i _ => (h i).decode⟩

def inverse (h : Labelled w p) : Labelled w (Program.inverse p) :=
  ⟨h.tags.reverse.map Tagged.inverse,by
    simp [Program.inverse,← h.decode,List.map_map,Function.comp_def]⟩

def onWires (h : Labelled w p) (e : W ↪ V) : Labelled w (Program.onWires e p) :=
  ⟨h.tags.map (Tagged.map e),by
    simp [Program.onWires,← h.decode,List.map_map,Function.comp_def]⟩

def toCode (h : Labelled w p) : Code W := h.tags.map Tagged.op

def source (h : Labelled w p) : Code.Labelled w h.toCode := ⟨h.tags,rfl⟩

theorem compile_source (h : Labelled w p) : h.toCode.compile = p := by
  rw [toCode,Code.compile,List.map_map]
  exact h.decode

theorem printable (h : Labelled w p) : Printable w p :=
  h.compile_source ▸ h.source.printable.compile

end Labelled
end Program

def Code.Labelled.compile {W : Type} {w : ℕ} {p : Code W} (h : Labelled w p) :
    Program.Labelled w p.compile :=
  ⟨h.tags,by simp only [Code.compile,← h.decode,List.map_map,Function.comp_def]; rfl⟩

end CoulombDynamics.Execution
