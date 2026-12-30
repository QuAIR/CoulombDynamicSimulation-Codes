module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Workspace.Deposit
public import CoulombDynamics.Execution.Implementation

/-!
# A complete circuit on the original data and a separate table
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Deposit

open Execution Model

variable {D W α : Type} [Fintype W] [Address W] [DecidableEq W] [Fintype D] [Address D] [DecidableEq D]
    [Fintype α] {S : (α → ℂ) → Prop} {A : Matrix α α ℂ}
    {d n m g w : ℕ} {ε G : ℝ}

def wrap (j : D ↪ W) (a : Bits W) (p : Program W) : Program (D ⊕ W) :=
  Code.compile (load j a) ++ Program.onWires .inr p ++ Program.inverse (Code.compile (load j a))

omit [DecidableEq W] [DecidableEq D] in
theorem wrap_length (j : D ↪ W) (a : Bits W) (p : Program W) :
    (wrap j a p).length ≤ p.length + 2*(Fintype.card W + 3*Fintype.card D) := by
  simp only [wrap,List.length_append,Program.length_onWires,Program.length_inverse,Code.length_compile]
  have := load_length j a
  omega

theorem wrap_depth (j : D ↪ W) (a : Bits W) {p : Program W} (hd : RunsIn p d) :
    RunsIn (wrap j a p) (d+8) := by
  rw [show d+8 = 4+d+4 by omega]
  exact ((load_depth j a).serial (hd.map _)).serial (load_depth j a).inverse

omit [Fintype W] [DecidableEq W] [Fintype D] [DecidableEq D] [Address D] [Address W] in
theorem inr_bits (y : Bits W) :
    extendBits (Function.Embedding.inr : W ↪ D ⊕ W) y = Sum.elim (0:Bits D) y := by
  funext w
  rcases w with d|w
  · exact overwrite_outside (Function.Embedding.inr : W ↪ D ⊕ W) y 0 (i:=.inl d)
      (by rintro ⟨_,⟨⟩⟩)
  exact overwrite_inside (Function.Embedding.inr : W ↪ D ⊕ W) y 0 w

theorem wrap_clean (j : D ↪ W) {l : α ↪ Bits D} {e : α ↪ Bits W}
    (a : Bits W) (ha : a ∘ j = 0)
    (hin : ∀ x, e x ∘ j = l x) (hout : ∀ x, rest j (e x) = rest j a)
    {p : Program W} (hc : Clean e S p A ε) :
    Clean (l.trans (pad D W)) S (wrap j a p) A ε := by
  apply (hc.onWires (Function.Embedding.inr : W ↪ D ⊕ W)).recode
  intro x
  rw [Function.Embedding.trans_apply,Function.Embedding.trans_apply,inr_bits]
  exact load_moves j a _ _ ha (hin x) (hout x)

theorem via_table {e : Config n m g ↪ Bits W} {B : Op n m g}
    (x₀ : Config n m g) (j : Data n (RecordWires m g) ↪ W)
    (hin : ∀ x, e x ∘ j = records n (recordCode m g) x)
    (hout : ∀ x, rest j (e x) = rest j (e x₀))
    {p : Program W} (hc : Clean e (fun _ => True) p B ε)
    (hd : RunsIn p d) (hw : Fintype.card W ≤ w)
    (hg : ((p.length+2*(Fintype.card W + 3*(n * Fintype.card (RecordWires m g))) : ℕ):ℝ) ≤ G) :
    AtDepth (fun _ => True) B ε w G (d+8) := by
  let a := overwrite j 0 (e x₀)
  have hu := wrap_clean j a (overwrite_comp _ _ _) hin
    (fun x => (hout x).trans (rest_overwrite j 0 (e x₀)).symm) hc
  apply AtDepth.of_program _ hu hw _ (wrap_depth _ _ hd)
  apply (Nat.cast_le.mpr (wrap_length j a p)).trans
  simpa only [Data,Fintype.card_prod,Fintype.card_fin] using hg

end CoulombDynamics.Workspace.Deposit
