module

public import CoulombDynamics.Endpoints.FullSystem
public import CoulombDynamics.Workspace.Borrow.Preprocess

/-!
# Streaming the full unsplit table

The data registers of the template are already zero. Thus the generic
operation that overwrites the electronic ports is redundant. A row
contains its own address, a directly indexed metadata word, and zeros.
The decoder requires no search over records or quantum configurations.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Borrow.Lookup.FullRows

open Model Execution
open CoulombDynamics.Frame (Label ScalarSample)
open CoulombDynamics.Partition CoulombDynamics.FinalTime.Full
open scoped Classical
set_option synthInstance.maxSize 2048

variable {n m g N w : ℕ} {σ : Type}

theorem zero_record (m : ℕ) (hg : 1 ≤ g) :
    recordCode m g (blank m hg) = 0 := by
  funext i
  rcases i with ⟨a,i⟩|i
  · change binaryCode _ 0 i = 0
    apply Fin.ext
    rw [binary_digit]
    simp
  change binaryCode g ⟨0,hg⟩ i = 0
  apply Fin.ext
  rw [binary_digit]
  simp

variable (D : Window.System n m g N w σ (Label n σ)) (j : Fin N ≃ Label n σ) (A : Type)

theorem skip_overwrite (hg : 1 ≤ g) (hd : Single D) :
    overwrite (ports j A w m g) 0 (loadAt D j A (fun _ => blank m hg)) =
      loadAt D j A (fun _ => blank m hg) := by
  apply bits_ext (ports j A w m g)
  · rw [overwrite_comp,ports_read _ _ _ hd]
    funext i
    exact (congrFun (zero_record m hg) i.2).symm
  rw [rest_overwrite]

def template (m g : ℕ) (f : Fin N → Bits (Window.Position w)) :
    Bits (CoulombDynamics.FinalTime.Full.Bus N w m g A) :=
  Sum.elim (fun q =>
    let j := q.1.val
    if hj : j < N then
      Sum.elim (Window.header w 1 1 j (2*N) N 1 j)
        (fun b => if b.1 then 0 else Sum.elim (f ⟨j,hj⟩) 0 b.2) q.2
    else Sum.elim (Window.header w 1 0 j (2*N) N 1 0) 0 q.2) 0

theorem blank_payload (hg : 1 ≤ g) (v : Option (Label n σ)) :
    Window.payload D.pack (root j).e
      (restrictAll D j (fun _ => blank m hg)) v = 0 := by
  rcases v with _|i
  · rfl
  rcases i with i|s
  · rw [Window.payload]
    split
    · exact zero_record _ _
    rfl
  rfl

theorem load (hg : 1 ≤ g) (hd : Single D) (hi : ∀ v, D.address v = (j.symm v).val) :
    overwrite (ports j A w m g) 0 (loadAt D j A (fun _ => blank m hg)) =
      template A m g (fun i => Window.metadata D.src (some (j i))) := by
  rw [skip_overwrite _ _ _ hg hd]
  funext v
  rcases v with ⟨i,v⟩|a
  · change Window.row D.pack D.decode (root j).e D.address D.src 1
      ((root j).slots N) 1 (restrictAll D j (fun _ => blank m hg)) i.val v = _
    rw [Window.row,root_slots,ite_eq_left i.isLt]
    change (if hx : i.val < N then
      Window.occupied D.pack D.decode (root j).e D.address D.src 1 (2*N) 1
        (restrictAll D j (fun _ => blank m hg)) ⟨i.val,hx⟩
      else Sum.elim (Window.header w 1 0 i.val (2*N) N 1 0) 0) v = _
    by_cases hx : i.val < N
    · rw [dite_eq_left hx]
      let x : Fin N := ⟨i.val,hx⟩
      have hu : D.address (j x) = i.val := by rw [hi,Equiv.symm_apply_apply]
      rcases v with v|⟨b,q⟩
      · change Window.header w 1 1 i.val (2*N) N 1 (D.address (j x)) v = _
        rw [hu]
        simp [template,hx]
      change Sum.elim (Window.metadata D.src (D.decode (j x) b))
        (Window.payload D.pack (root j).e (restrictAll D j (fun _ => blank m hg))
          (D.decode (j x) b)) q = _
      rw [blank_payload,hd]
      cases b <;> cases q <;> simp [template,hx,Window.metadata,x]
    rw [dite_eq_right hx]
    simp [template,hx]
  rfl

end CoulombDynamics.Workspace.Borrow.Lookup.FullRows
