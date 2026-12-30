module

public import CoulombDynamics.Leaf.WindowData

/-!
# Hits and spectator rows of a loaded window

The window layout is a fixed encoding of the local state.
Header bits never depend on the momentum. A row outside the
selected support retains both of its records.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator

open CoulombDynamics.Model CoulombDynamics.Frame
open scoped Classical


open CoulombDynamics.Execution CoulombDynamics.Workspace CoulombDynamics.Leaf.Formula
open CoulombDynamics.Partition CoulombDynamics.Leaf.Rates
set_option synthInstance.maxSize 2048

variable {n m g q b w d s : ℕ} {z : FinalTime.Stage} {p : Parameters} {T : ℝ}
  {r : ScalarSample p T b}


namespace Branch

namespace WindowData
variable {R : ℕ} {B : Branch z r n m g q w d s} (D : WindowData R B)

variable {u δ : ℝ} {h : 0 < r.beta} {y : Config n m g}

theorem stat_hit (j : Fin w) (i : Position q)
    (hp : B.request.Picks B.count i.1.val j.val) :
    Payload.stat r B.focus R i = D.array B.config ∘ headerLane j i.2 := by
  rw [header_row _ _ _ _ hp.lt,Payload.stat,focus,Request.item_hit _ _ _ hp]

theorem data_hit (x : Config n m g) (j : Fin w) (i : Position q)
    (hp : B.request.Picks B.count i.1.val j.val) :
    Payload.data B.focus x i = D.array x ∘ dataLane j i.2 := by
  rw [data_row _ _ _ _ hp.lt,Payload.data,focus,Request.item_hit _ _ _ hp]

include D in
theorem stat_miss (i : Position q)
    (hp : ¬∃ j : Fin w, B.request.Picks B.count i.1.val j.val) :
    Payload.stat r B.focus R i = 0 := by
  have hn : ¬∃ k, B.request.Picks B.count i.1.val k := by
    rintro ⟨k,hk⟩
    exact hp ⟨⟨k,hk.lt.trans_le (D.lo.trans D.hi)⟩,hk⟩
  rw [Payload.stat,focus,Request.item_miss _ _ _ hn]
  rfl

include D in
theorem data_miss (i : Position q)
    (hp : ¬∃ j : Fin w, B.request.Picks B.count i.1.val j.val) :
    Payload.data B.focus B.config i = 0 := by
  have hn : ¬∃ k, B.request.Picks B.count i.1.val k := by
    rintro ⟨k,hk⟩
    exact hp ⟨⟨k,hk.lt.trans_le (D.lo.trans D.hi)⟩,hk⟩
  rw [Payload.data,focus,Request.item_miss _ _ _ hn]
  rfl

theorem top (x y : Config n m g) (j : Fin w) (a : Window.Header R) :
    D.array x (j,.inl a) = D.array y (j,.inl a) := by
  simp only [array,Window.store,Window.row]
  split_ifs <;> rfl

theorem static (x y : Config n m g) (j : Fin w) (u : Bool) (a : Window.Position R) :
    D.array x (headerLane j u a) = D.array y (headerLane j u a) := by
  change D.array x (j,.inr (u,.inl a)) = D.array y (j,.inr (u,.inl a))
  simp only [array,Window.store,Window.row]
  split_ifs <;> rfl

theorem untouched (hm : B.Moves h u δ y) (j : Fin w) (b : Bool)
    (hp : ¬∃ i : Fin (q+1), B.request.Picks B.count i.val j.val) :
    D.array y ∘ dataLane j b = D.array B.config ∘ dataLane j b := by
  by_cases hj : j.val < B.count
  · rw [data_row _ _ _ _ hj,data_row _ _ _ _ hj]
    let i : Fin B.count := ⟨j.val,hj⟩
    have hi : i ∉ B.request.selected B.count := by
      intro he
      obtain ⟨l,hl,hp'⟩ := Request.Picks.exists_iff.mpr he
      exact hp ⟨⟨l,hl⟩,hp'⟩
    cases hd : B.catalog.decode (B.embedding ⟨j.val,hj⟩) b with
    | none => rfl
    | some a =>
      cases a with
      | inr a => rfl
      | inl a =>
        have he := ((B.catalog.correct _ _ _).mp hd).1
        have hv : B.catalog.pack (.inl a) ∉ (B.request.selected B.count).map B.embedding := by
          rw [he,Finset.mem_map']
          exact hi
        simp [Payload.quantum,hm.respects.outside a hv]
  · funext i
    change D.array y (j,.inr (b,.inr i)) = D.array B.config (j,.inr (b,.inr i))
    simp only [array,Window.store,Window.row,dite_eq_right hj]
end WindowData

end Branch
end CoulombDynamics.Leaf
