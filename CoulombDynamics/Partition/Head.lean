module

public import CoulombDynamics.Partition.ReadInto
public import CoulombDynamics.Partition.CellArray
public import CoulombDynamics.Partition.ReadHeader

/-!
# Computing all large group head controls in parallel
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.Window

open Execution Workspace Workspace.Network ColorWord ControlWord
open scoped Classical Matrix.Norms.L2Operator
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 600000

variable {n m g N S Q P w : ℕ} {J V σ : Type}

namespace Head

def ports : ((Fin S × Header w) ⊕ Fin S × Unit) ↪ Register N Q P S w m g where
  toFun
    | .inl (i,b) => .inl (i,.inl b)
    | .inr (i,u) => .inr (i,.inr u)
  inj' := by rintro (⟨i,a⟩|⟨i,a⟩) (⟨j,b⟩|⟨j,b⟩) h <;> simp_all

def roots (Q S w : ℕ) := Parallel.rows (Fin S) (Read.root w Q)

def openAll (N Q P S w m g : ℕ) : Procedure (Register N Q P S w m g) :=
  Procedure.readInto (roots Q S w) ports

theorem idle : (openAll N Q P S w m g).Idle := by
  apply Procedure.readInto_idle
  funext i
  exact Read.root_zero w Q

def cost (w Q : ℕ) := 2*(Read.root w Q).size+1

theorem fits : (openAll N Q P S w m g).Fits (S * cost w Q) (cost w Q) :=
  Procedure.readInto_fits _ _ (Parallel.row_rate _ _) (by simp)

end Head

namespace Layout

variable (A : Layout N S J V) (D : System n m g N w σ V)

theorem is_root (hw : 2*N < 2^w) (hl : leafWidth Q < 2^w) (i : Fin S) :
    (Head.roots Q S w).run (A.headers D) (i,()) = 1 ↔ i ∈ Set.range (A.socket Q) := by
  have hr (j : J) (q : Fin (A.len j)) :
      (Head.roots Q S w).run (A.headers D) (A.cells.atRow j q,()) = 1 ↔
        (A.span j).internal N Q ∧ q.val = 0 := by
    rw [Head.roots,Parallel.rows_eval,headers]
    have he := funext (A.cells.write_row (A.metadata D) j q)
    rw [he,(A.readout D hw j q).root hl,← (A.span j).large_iff]
  constructor
  · intro h
    rcases A.cells.cases_row i with hg|⟨j,q,rfl⟩
    · rw [Head.roots,Parallel.rows_eval,headers] at h
      have he : (fun b => A.cells.write (A.metadata D) (i,b)) = 0 :=
        funext (A.cells.write_gap _ hg)
      rw [he,Read.root_zero] at h
      contradiction
    obtain ⟨hj,hq⟩ := (hr j q).mp h
    exact ⟨⟨j,hj⟩,Fin.ext (show A.cells.start j = A.cells.start j + q.val by omega)⟩
  rintro ⟨j,rfl⟩
  let q : Fin (A.len j.val) := ⟨0,A.cells.positive _⟩
  have he : A.socket Q j = A.cells.atRow j.val q := Fin.ext (Nat.add_zero _).symm
  rw [he,hr]
  exact ⟨j.property,rfl⟩

theorem opened_flag (P : ℕ) (hw : 2*N < 2^w) (hl : leafWidth Q < 2^w) (i : Fin S) :
    Bank.patch (A.socket Q) (fun _ => ControlWord.initial (SeedWires N Q P) (innerCount Q))
      (i,.inr ()) = (Head.roots Q S w).run (A.headers D) (i,()) := by
  let v := fun _ : A.jobs Q => ControlWord.initial (SeedWires N Q P) (innerCount Q)
  change (Bank.patch (A.socket Q) v ∘ Bank.port i) (.inr ()) = _
  by_cases h : i ∈ Set.range (A.socket Q)
  · rw [(A.is_root D hw hl i).mpr h]
    obtain ⟨j,rfl⟩ := h
    rw [Bank.patch_at]
    rfl
  rw [Bank.patch_off _ _ h]
  have hn := mt (A.is_root D hw hl i).mp h
  generalize (Head.roots Q S w).run (A.headers D) (i,()) = u at *
  change (0 : Fin 2) = u
  fin_cases u
  · rfl
  exact (hn rfl).elim

theorem open_moves (P : ℕ) (hw : 2*N < 2^w) (hl : leafWidth Q < 2^w) :
    (Head.openAll N Q P S w m g).MovesOn
      ((A.embedding D).trans (pad _ (Keys N Q P S))) (A.opened D Q P) := by
  intro x
  apply Procedure.readInto_moves (Head.roots Q S w) Head.ports _ _ (A.headers D)
  · rintro ⟨i,b⟩
    exact A.extract_header D x i b
  · intro j
    rfl
  · rintro ⟨i,⟨⟩⟩
    exact A.opened_flag D P hw hl i
  rintro (a|⟨i,b|u⟩) h
  · rfl
  · let v := fun _ : A.jobs Q => ControlWord.initial (SeedWires N Q P) (innerCount Q)
    change (Bank.patch (A.socket Q) v ∘ Bank.port i) (.inl b) = 0
    by_cases hi : i ∈ Set.range (A.socket Q)
    · obtain ⟨j,rfl⟩ := hi
      rw [Bank.patch_at]
      rfl
    rw [Bank.patch_off _ _ hi]
    rfl
  exact False.elim (h ⟨(i,u),rfl⟩)

end Layout
end CoulombDynamics.Partition.Window
