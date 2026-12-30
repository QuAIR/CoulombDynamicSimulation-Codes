module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Workspace.Signed

/-!
# Comparison and selection on arbitrary finite wire names
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Network

open Execution

variable {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [Address O] [DecidableEq O]

def pack (O : Type) [Fintype O] [Address O] [DecidableEq O] : Network O (Fin (Fintype.card O)) :=
  route (Address.number O).symm

def unpack (O : Type) [Fintype O] [Address O] [DecidableEq O] : Network (Fin (Fintype.card O)) O :=
  route (Address.number O)

@[simp] theorem run_pack (x : Bits O) :
    (pack O).run x = x ∘ (Address.number O).symm := rfl

@[simp] theorem unpack_pack (x : Bits O) : (unpack O).run ((pack O).run x) = x := by
  funext i
  simp [unpack]

theorem pack_injective (O : Type) [Fintype O] [Address O] [DecidableEq O] :
    Function.Injective (pack O).run :=
  Function.LeftInverse.injective unpack_pack

@[simp] theorem size_pack : (pack O).size = Fintype.card O := by simp [pack]
@[simp] theorem size_unpack : (unpack O).size = Fintype.card O := by simp [unpack]

def same (p q : Network I O) : Network I Unit :=
  ((p.thenNet (pack O)).fork (q.thenNet (pack O))).thenNet (equal _)

theorem run_same (p q : Network I O) (x : Bits I) :
    (same p q).run x () = if p.run x = q.run x then 1 else 0 := by
  rw [same, run_thenNet, run_fork, run_thenNet, run_thenNet, run_equal]
  simp only [(pack_injective O).eq_iff]

theorem size_same (p q : Network I O) :
    (same p q).size ≤ p.size + q.size + 26*(Fintype.card O)^2 + 154*Fintype.card O + 21 := by
  simp only [same, size_thenNet, size_fork, size_pack, Fintype.card_sum, Fintype.card_fin]
  have := size_equal (Fintype.card O)
  omega

def mux (b : Network I Unit) (p q : Network I O) : Network I O :=
  (chooseWord b (p.thenNet (pack O)) (q.thenNet (pack O))).thenNet (unpack O)

theorem run_mux (b : Network I Unit) (p q : Network I O) (x : Bits I) :
    (mux b p q).run x = if b.run x () = 1 then p.run x else q.run x := by
  rw [mux, run_thenNet, run_chooseWord, run_thenNet, run_thenNet]
  split <;> exact unpack_pack _

theorem size_mux (b : Network I Unit) (p q : Network I O) :
    (mux b p q).size ≤ b.size + p.size + q.size + (Fintype.card O)^2 +
        28*Fintype.card O + 1 := by
  rw [mux, size_thenNet, size_unpack, Fintype.card_fin]
  have := size_chooseWord b (p.thenNet (pack O)) (q.thenNet (pack O))
  simp only [size_thenNet, size_pack] at this
  omega

end CoulombDynamics.Workspace.Network
