module

public import CoulombDynamics.Endpoints.RootFlow
public import CoulombDynamics.Workspace.Deposited

/-!
# Exact locations of the original data inside the full array
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.FinalTime.Full

open Model Execution CoulombDynamics.Frame

open CoulombDynamics.Partition CoulombDynamics.Partition.ColorWord Matrix
open scoped Matrix.Norms.L2Operator

open scoped Classical
set_option synthInstance.maxSize 2048

variable {n m g N w : ℕ} {σ : Type}

section
variable {V : Type} (D : Window.System n m g N w σ V) (j : Fin N ≃ V) (A : Type)

theorem fits : (root j).count ≤ (root j).slots N := by
  rw [root_slots]
  exact Nat.le_mul_of_pos_left _ (by decide)

abbrev Bus (N w m g : ℕ) (A : Type) := Window.Array (2*N) w m g ⊕ A

def input : D.Data (root j) ↪ Bits (Bus N w m g A) :=
  (D.encodeAt (root j) (fits j) (root_slots j).le).trans (pad _ A)

def loadAt : Config n m g ↪ Bits (Bus N w m g A) :=
  (restrictAll D j).toEmbedding.trans (input D j A)

end

variable (D : Window.System n m g N w σ (Label n σ)) (j : Fin N ≃ Label n σ) (A : Type)

def Single : Prop := ∀ v r, D.decode v r = if r then none else some v

def ports (w m g : ℕ) : Data n (RecordWires m g) ↪ Bus N w m g A where
  toFun d := .inl (Fin.castLE (Nat.le_mul_of_pos_left N (by decide : 0 < 2))
    (j.symm (.inl d.1)), .inr (false,.inr d.2))
  inj' := by
    rintro ⟨i,k⟩ ⟨i',k'⟩ h
    simp only [Sum.inl.injEq,Prod.mk.injEq,Sum.inr.injEq] at h
    have he : j.symm (.inl i) = j.symm (.inl i') := Fin.ext (congrArg (fun z : Fin (2*N) => z.val) h.1)
    exact Prod.ext (Sum.inl.inj (j.symm.injective he)) h.2.2

theorem ports_read (hd : Single D) (x : Config n m g) :
    loadAt D j A x ∘ ports j A w m g = records n (recordCode m g) x := by
  funext d
  obtain ⟨i,k⟩ := d
  have h : D.decode ((root j).e (j.symm (.inl i))) false = some (.inl i) := by
    rw [hd]
    exact congrArg some (j.apply_symm_apply _)
  exact Window.read_electron D.pack D.decode (root j).e D.address D.src (2*N) 1
    (fits j) (root_slots j).le 1 (restrictAll D j x) ⟨i,active_all D j i⟩ _ false h k

theorem ports_outside (hd : Single D) (x y : Config n m g) :
    rest (ports j A w m g) (loadAt D j A x) = rest (ports j A w m g) (loadAt D j A y) := by
  funext z
  obtain ⟨z,hz⟩ := z
  rcases z with ⟨s,l⟩|a
  · change Window.row D.pack D.decode (root j).e D.address D.src 1
      ((root j).slots N) 1 (restrictAll D j x) s.val l =
      Window.row D.pack D.decode (root j).e D.address D.src 1
      ((root j).slots N) 1 (restrictAll D j y) s.val l
    unfold Window.row
    split
    · split
      · rename_i hs
        rcases l with l|⟨r,l|k⟩
        · rfl
        · rfl
        let a := (⟨s.val,hs⟩ : Fin N)
        change Window.payload _ _ _ (D.decode (j a) r) k =
          Window.payload _ _ _ (D.decode (j a) r) k
        rw [hd]
        cases r with
        | true => rfl
        | false =>
          simp only [Bool.false_eq_true,ite_false]
          cases h : j a with
          | inr => rfl
          | inl i =>
            exfalso
            apply hz
            refine ⟨(i,k),?_⟩
            have hh : j.symm (.inl i) = a := j.symm_apply_eq.mpr h.symm
            change Sum.inl (_,_) = _
            simp only [hh,Sum.inl.injEq,Prod.mk.injEq,and_true]
            exact Fin.ext rfl
      · rfl
    · rfl
  rfl

end CoulombDynamics.FinalTime.Full
