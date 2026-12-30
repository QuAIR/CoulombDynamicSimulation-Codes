module

public import CoulombDynamics.Workspace.Borrow.Loaded
public import CoulombDynamics.Workspace.Borrow.TransferRows

/-!
# Encoding after transfer to a window

Nonparticipating front rows need not be clean. They remain in the
original array. Participating rows are zeroed by the same swaps that
move their payloads to the window.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Borrow

open Execution Function.Embedding

variable {D J α β X Y R T : Type} {K : β → Type}

abbrev Extra (Y R T : Type) := (Y ⊕ R) ⊕ T
abbrev Area (J D X Y R T : Type) := LocalBus J D X ⊕ Extra Y R T

def worker : Y ⊕ R ↪ Area J D X Y R T := inl.trans inr
def viewer : X ↪ Area J D X Y R T := inr.trans inl

theorem viewer_apart : Apart (viewer : X ↪ Area J D X Y R T) worker := by
  intro i j he
  cases he

def waiting (x : J → Bits D) (z : Bits X) (u : Bits Y) : Bits (Area J D X Y R T) :=
  Sum.elim (Sum.elim (Function.uncurry x) z) (Sum.elim (Sum.elim u 0) 0)

variable (c : α ↪ Bits D) (r : β ↪ Bits X) (s : (z : β) → K z ↪ J)
  (d : (z : β) → (K z → α) ↪ Bits Y)

theorem waiting_initial (x : J → α) (z : β) :
    ((visible J c r).trans (pad _ (Extra Y R T))) (x,z) =
      waiting (c ∘ x) (r z) 0 := by
  funext i
  rcases i with (i|i)|(i|i)|i <;> rfl

def residence (R T : Type) : (J → α) × β ↪ Bits (Area J D X Y R T) where
  toFun q := waiting (pruned (s q.2) (c ∘ q.1)) (r q.2) (d q.2 (q.1 ∘ s q.2))
  inj' := by
    rintro ⟨x,a⟩ ⟨y,b⟩ h
    have he : a = b := r.injective (funext fun i => congrFun h (viewer i))
    subst b
    have hs : x ∘ s a = y ∘ s a :=
      (d a).injective (funext fun i => congrFun h (worker (.inl i)))
    have hn : pruned (s a) (c ∘ x) = pruned (s a) (c ∘ y) :=
      funext fun i => funext fun k => congrFun h (.inl (.inl (i,k)))
    refine Prod.ext (funext fun i => ?_) rfl
    by_cases hi : i ∈ Set.range (s a)
    · obtain ⟨t,rfl⟩ := hi
      exact congrFun hs t
    exact c.injective ((pruned_eq_iff ..).mp hn i hi)

theorem residence_loaded (R T : Type) :
    Loaded (residence c r s d R T) viewer r worker s d where
  tags _ _ := by funext i; rfl
  view _ _ := by funext i; rfl
  work _ _ _ := rfl
  outside x y z := by
    rw [rest_eq_iff]
    constructor
    · intro h
      have hn : pruned (s z) (c ∘ y) = pruned (s z) (c ∘ x) :=
        funext fun i => funext fun k => h (.inl (.inl (i,k))) (by rintro ⟨t,ht⟩; cases ht)
      exact fun i hi => c.injective ((pruned_eq_iff ..).mp hn i hi)
    intro h
    have hn : pruned (s z) (c ∘ y) = pruned (s z) (c ∘ x) :=
      (pruned_eq_iff ..).mpr fun i hi => congrArg c (h _ hi)
    rintro ((⟨i,k⟩|i)|(i|i)|i) hi
    · exact congrFun (congrFun hn i) k
    · rfl
    · exact False.elim (hi ⟨i,rfl⟩)
    · rfl
    rfl

end CoulombDynamics.Workspace.Borrow
