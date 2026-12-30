module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Workspace.Borrow.Paint

/-!
# In-place loading of one compact block

The window is temporarily unpartitioned. Conditional XORs at fixed
addresses write exactly the selected metadata, in increasing address
order after repartitioning. This needs no temporary array of payloads.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Borrow.Block

open Execution Function.Embedding Fin.NatCast
set_option synthInstance.maxSize 8192

variable {n m w : ℕ} {X Y I : Type}

abbrev PackPool (m w : ℕ) := Routing.Scratch m w ⊕ Routing.Pool m
abbrev PackWires (n : ℕ) (I X : Type) (m w : ℕ) := (Fin n × I) ⊕ X ⊕ PackPool m w

def packed (m w : ℕ) (x : Bits X) (u : Fin n → Bits I) : Bits (PackWires n I X m w) :=
  triple (Function.uncurry u) x 0

def sortAt : Routing.ArrayWires n I X m w ↪ PackWires n I X m w :=
  sumMap (Function.Embedding.refl _) (sumMap (Function.Embedding.refl _) inl)

def paintAt : PaintWires n I X m ↪ PackWires n I X m w :=
  sumMap (Function.Embedding.refl _) (sumMap (Function.Embedding.refl _) inr)

variable [Fintype I] [Address I] [DecidableEq I] [Fintype X] [DecidableEq X]
  (d : Y → Bits I) (b : Block n X m Y)

def compact (w : ℕ) : Code (PackWires n I X m w) :=
  let p := Code.onWires sortAt (Routing.partition w I b.test)
  Code.inverse p ++ Code.onWires paintAt (paint d b) ++ p

omit [DecidableEq I] in
theorem compact_length (w : ℕ) :
    (compact d b w).length ≤
      2*(w*n*Routing.fuseCost m w (Fintype.card I)) + n*(4*m+2+5*Fintype.card I) := by
  simp only [compact,List.length_append,Code.length_inverse,Code.length_onWires]
  have := Routing.partition_length w I b.test
  have := paint_length d b
  omega

theorem sort_moves {x : Bits X} {u v : Fin n → Bits I}
    (h : Moves (Routing.partition w I b.test) (Routing.arrayState m w x u)
      (Routing.arrayState m w x v)) :
    Moves (Code.onWires sortAt (Routing.partition w I b.test))
      (packed m w x u) (packed m w x v) := by
  apply Moves.onWires
  · convert h using 1 <;> funext i <;> rcases i with i|i|i <;> rfl
  rw [rest_eq_iff]
  rintro (i|i|i) hi
  · exact False.elim (hi ⟨.inl i,rfl⟩)
  · rfl
  rfl

theorem paint_packed (w : ℕ) (x : Bits X) (u : Fin n → Bits I) :
    Moves (Code.onWires paintAt (paint d b)) (packed m w x u)
      (packed m w x (fun i => u i + piece d b x i)) := by
  apply Moves.onWires
  · convert paint_moves d b x u using 1 <;> funext i <;> rcases i with i|i|i <;> rfl
  rw [rest_eq_iff]
  rintro (i|i|i) hi
  · exact False.elim (hi ⟨.inl i,rfl⟩)
  · rfl
  rfl

omit [Fintype I] [DecidableEq I] [Address I] in
theorem piece_packed (x : Bits X) {π : Equiv.Perm (Fin n)}
    (h : Routing.Stable b.test x π) (i : Fin n) :
    piece d b x (π i) = tableRows n d (chosen x b) i := by
  rw [piece,tableRows]
  by_cases hi : i.val < (chosen x b).length
  · rw [dite_eq_left hi,chosen_at b x h hi,ite_eq_left ((h.selected i).mpr (by simpa using hi))]
  rw [dite_eq_right hi,ite_eq_right]
  exact mt (h.selected i).mp (by simpa using hi)

theorem compact_moves (hn : n < 2^w) (x : Bits X) (u : Fin n → Bits I) :
    Moves (compact d b w) (packed m w x u)
      (packed m w x (fun i => u i + tableRows n d (chosen x b) i)) := by
  obtain ⟨π,hπ,hf,_⟩ := Routing.partition_moves w I b.test hn x
  have h₁ := sort_moves b (hf (u ∘ π.symm))
  rw [show (u ∘ π.symm) ∘ π = u by funext; simp] at h₁
  have h₂ := sort_moves b (hf (fun i => (u ∘ π.symm) i + piece d b x i))
  have he : (fun i => (u ∘ π.symm) i + piece d b x i) ∘ π =
      fun i => u i + tableRows n d (chosen x b) i := by
    funext i
    simp only [Function.comp_apply,Equiv.symm_apply_apply,piece_packed d b x hπ]
  rw [he] at h₂
  exact (h₁.inverse.append (paint_packed d b w x (u ∘ π.symm))).append h₂

omit [Fintype I] [DecidableEq I] [Address I] in
theorem table_append [NeZero n] (u v : List Y) (h : u.length+v.length ≤ n) (i : Fin n) :
    tableRows n d (u++v) (i+(u.length:Fin n)) =
      tableRows n d u (i+(u.length:Fin n)) + tableRows n d v i := by
  have hlen : (u++v).length = u.length+v.length := by simp
  let j := i + (u.length : Fin n)
  have hj : j.val = (i.val+u.length)%n := by
    change (i.val+u.length%n)%n = _
    rw [Nat.add_mod_mod]
  change tableRows n d (u++v) j = tableRows n d u j + _
  by_cases hw : i.val+u.length < n
  · rw [Nat.mod_eq_of_lt hw] at hj
    rw [tableRows,tableRows,tableRows,dite_eq_right (by omega : ¬ j.val < u.length),zero_add]
    split
    · rename_i ht
      rw [List.getElem_append_right (by omega),dite_eq_left (by omega)]
      simp only [show j.val-u.length = i.val by omega]
    rename_i ht
    rw [dite_eq_right (by omega)]
  have hs : j.val = i.val+u.length-n := by
    rw [hj,Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
  rw [tableRows,tableRows,tableRows,dite_eq_right (by omega : ¬ i.val < v.length),add_zero,
    dite_eq_left (by omega),dite_eq_left (by omega),List.getElem_append_left (by omega)]

end CoulombDynamics.Workspace.Borrow.Block
