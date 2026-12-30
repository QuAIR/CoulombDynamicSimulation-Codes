module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Partition.Layers
public import CoulombDynamics.Partition.Reindex

/-!
# Entries of a parallel bank of gate lists
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.Bank

open Execution Matrix Finset
open scoped Classical Matrix.Norms.L2Operator

variable {I W D : Type}

def port (i : I) : W ↪ I × W :=
  ⟨Prod.mk i,fun _ _ h => congrArg Prod.snd h⟩

theorem port_apart {i j : I} (h : i ≠ j) : Apart (port (W := W) i) (port j) :=
  fun _ _ he => h (congrArg Prod.fst he)

def read (I W : Type) : Bits (I × W) ≃ (I → Bits W) where
  toFun := Function.curry
  invFun := Function.uncurry
  left_inv _ := rfl
  right_inv _ := rfl

theorem outside (i : I) (x y : Bits (I × W)) :
    rest (port i) x = rest (port i) y ↔
      (fun j : {j // j ≠ i} => read I W x j.val) =
        (fun j : {j // j ≠ i} => read I W y j.val) := by
  rw [rest_eq_iff]
  constructor
  · intro h
    funext j a
    exact h (j.val,a) (by rintro ⟨b,hb⟩; exact j.property (congrArg Prod.fst hb.symm))
  · rintro h ⟨j,a⟩ ha
    have hj : j ≠ i := fun e => ha ⟨a,by subst j; rfl⟩
    exact congrFun (congrFun h ⟨j,hj⟩) a

variable [Fintype I] [Address I] [DecidableEq I] [Fintype W] [DecidableEq W] (p : I → Program W)

def programs (p : I → Program W) (i : I) := Program.onWires (port i) (p i)

def together (p : I → Program W) := array (programs p)

omit [Address I] in
theorem local_entry (i : I) :
    Program.eval (programs p i) =
      (layer (Function.Embedding.refl I) (fun j => Program.eval (p j)) [i]).submatrix
        (read I W) (read I W) := by
  erw [programs,Program.eval_onWires,layer_on (Function.Embedding.refl I) _ i]
  ext x y
  rw [place_apply,submatrix_apply,Subsystem.inflate_apply]
  change _ = if (fun j : {j // j ≠ i} => read I W x j.val) =
      (fun j : {j // j ≠ i} => read I W y j.val) then _ else _
  by_cases h : rest (port i) x = rest (port i) y
  · rw [ite_eq_left h,ite_eq_left ((outside i x y).mp h),mul_one]
    rfl
  rw [ite_eq_right h,ite_eq_right (mt (outside i x y).mpr h),mul_zero]

omit [Address I] in
theorem line_entry (l : List I) (hl : l.Nodup) :
    Program.eval (line (programs p) l) =
      (layer (Function.Embedding.refl I) (fun j => Program.eval (p j)) l).submatrix
        (read I W) (read I W) := by
  induction l with
  | nil => rw [layer_nil,submatrix_one_equiv]; simp [line]
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hl
    change Program.eval (programs p i ++ line (programs p) l) = _
    rw [Program.eval_append,ih hl,local_entry,layer_step _ _ hi,submatrix_mul_equiv]

theorem product_entry (x y : Bits (I × W)) :
    Program.eval (together p) x y = ∏ i, Program.eval (p i) (x ∘ port i) (y ∘ port i) := by
  rw [together,array,line_entry p _ (Address.nodup _),layer_all,submatrix_apply,Independent.apply]
  rfl

theorem placed_entry [Fintype D] [DecidableEq D] (x y : Bits (D ⊕ I × W)) :
    Program.eval (Program.onWires Function.Embedding.inr (together p)) x y =
      (1 : Operator D) (x ∘ Sum.inl) (y ∘ Sum.inl) *
        ∏ i, Program.eval (p i) ((x ∘ Sum.inr) ∘ port i) ((y ∘ Sum.inr) ∘ port i) := by
  rw [Program.eval_onWires,place_right,tensor_apply,product_entry]

omit [Fintype W] in
theorem together_depth {d : ℕ} (hd : ∀ i, RunsIn (p i) d) :
    RunsIn (together p) d := depth port p hd (fun _ _ h => port_apart h)

omit [DecidableEq I] [Fintype W] [DecidableEq W] in
theorem together_length {d : ℕ} (hd : ∀ i, (p i).length ≤ d) :
    (together p).length ≤ Fintype.card I * d :=
  length _ (fun i => by rw [programs,Program.length_onWires]; exact hd i)

end CoulombDynamics.Partition.Bank
