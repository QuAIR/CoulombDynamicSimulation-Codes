module

public import CoulombDynamics.Uniform.Stream.TaggedPass
public import CoulombDynamics.Execution.Address

/-!
# Direct address evaluation of a row loop

The executable side of the loop takes its length from the extent
field and obtains the row from the inverse address map. The equality
with a pass over the list of entries is used only for its specification.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Uniform

open Execution

variable {ι α W : Type} {w n r d : ℕ}

namespace Stream

theorem loop_ext {m n : ℕ} {f : Fin m → Stream α} {g : Fin n → Stream α}
    (h : m = n) (he : ∀ i j, i.val = j.val → f i = g j) :
    loop m f = loop n g := by
  subst n
  exact congrArg (loop m) (funext fun i => he i i rfl)

theorem indexed_eq [Fintype ι] [Address ι] (f : ι → Stream α) :
    loop (Address.extent ι) (fun i => f (Address.key.symm i)) =
      loop (Address.entries ι).length (fun i => f ((Address.entries ι).get i)) := by
  apply loop_ext (by rw [Address.length,Address.card_eq])
  intro i j h
  congr 1
  rw [List.get_eq_getElem]
  simp only [Address.entries,List.getElem_ofFn]
  apply congrArg Address.key.symm
  exact Fin.ext h

theorem Port.unique {s : Stream α} (x y : Port s) : x = y := by
  have h : x.ask = y.ask := by
    funext B rev j
    rw [x.correct,y.correct]
  cases x
  cases y
  cases h
  rfl

end Stream

namespace Annotated

variable [Fintype ι] [Address ι]

def indexed {f : ι → Stream (Instruction W)} (a : ∀ i, Annotated w (f i)) :
    Annotated w (.loop (Address.entries ι).length (fun i => f ((Address.entries ι).get i))) :=
  (loop (n:=Address.extent ι) (f:=fun i => f (Address.key.symm i))
    (fun i => a (Address.key.symm i))).cast (Stream.indexed_eq f)

def eachAt (f : ι → Code W) (x : ∀ i, Walk n r d (f i))
    (a : ∀ i, Annotated w (x i).code) :
    Annotated w (Walk.each (Address.entries ι) f x).code :=
  indexed (f:=fun i => (x i).code) a

def scanAt (n : ℕ) (f : ι → Code W) (hf : ∀ i, (f i).length ≤ r)
    (hn : Fintype.card ι ≤ n) (a : ∀ i, Code.Labelled w (f i)) :
    Annotated w (Walk.pass n (Address.entries ι) f hf (by simpa using hn)).code :=
  indexed (f:=fun i => .leaf (f i)) (fun i => leaf (a i))

theorem unique {s : Stream (Instruction W)} (x y : Annotated w s) (h : x.code = y.code) :
    x = y := by
  rcases x with ⟨x,hx,px⟩
  rcases y with ⟨y,hy,py⟩
  change x = y at h
  subst y
  rw [Stream.Port.unique px py]

theorem scanAt_eq (n : ℕ) (f : ι → Code W) (hf : ∀ i, (f i).length ≤ r)
    (hn : Fintype.card ι ≤ n) (a : ∀ i, Code.Labelled w (f i)) :
    scanAt n f hf hn a = pass n (Address.entries ι) f hf (by simpa using hn) a :=
  unique _ _ (Stream.indexed_eq (fun i => .leaf (a i).tags))

theorem eachAt_eq (f : ι → Code W) (x : ∀ i, Walk n r d (f i))
    (a : ∀ i, Annotated w (x i).code) :
    eachAt f x a = each (Address.entries ι) f x a :=
  unique _ _ (Stream.indexed_eq (fun i => (a i).code))

end Annotated

namespace Marked

variable [Fintype ι] [Address ι]

def indexed {f : ι → Stream (Gate W)} (a : ∀ i, Marked w (f i)) :
    Marked w (.loop (Address.entries ι).length (fun i => f ((Address.entries ι).get i))) :=
  (loop (n:=Address.extent ι) (f:=fun i => f (Address.key.symm i))
    (fun i => a (Address.key.symm i))).cast (Stream.indexed_eq f)

def eachAt (f : ι → Program W) (x : ∀ i, Walk n r d (f i))
    (a : ∀ i, Marked w (x i).code) :
    Marked w (Walk.each (Address.entries ι) f x).code :=
  indexed (f:=fun i => (x i).code) a

theorem unique {s : Stream (Gate W)} (x y : Marked w s) (h : x.code = y.code) :
    x = y := by
  rcases x with ⟨x,hx,px⟩
  rcases y with ⟨y,hy,py⟩
  change x = y at h
  subst y
  rw [Stream.Port.unique px py]

theorem eachAt_eq (f : ι → Program W) (x : ∀ i, Walk n r d (f i))
    (a : ∀ i, Marked w (x i).code) :
    eachAt f x a = each (Address.entries ι) f x a :=
  unique _ _ (Stream.indexed_eq (fun i => (a i).code))

end Marked
end CoulombDynamics.Uniform
