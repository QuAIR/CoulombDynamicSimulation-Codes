module

public import CoulombDynamics.Fermion.Packet

/-!
# Cubes of allowed momentum indices

Each cube lies entirely in the nonnegative octant. Adjacent cubes for
the tested orbital and its companion differ only in the first coordinate.
-/

@[expose] public section

noncomputable section

open Finset
open CoulombDynamics.Model (Momentum Record Lattice idx)

namespace CoulombDynamics.Fermion

variable {m g W r : ℕ} {o u v : Lattice} {s : Fin g}

theorem grid_card (r : ℕ) : Fintype.card (Grid r) = r ^ 3 := by simp [Grid]

/-- A total encoder. We only use its value when all coordinates lie within the cutoff. -/
def encode (m : ℕ) (v : Lattice) : Momentum m :=
  if h : ∃ a : Momentum m, idx a = v then h.choose else fun _ => 0

theorem idx_encode (h : ∀ i, -(m : ℤ) ≤ v i ∧ v i ≤ m) : idx (encode m v) = v := by
  have he := (Model.exists_idx v).mpr h
  rw [encode, dite_eq_left he]
  exact he.choose_spec

def Inside (m W : ℕ) (o : Lattice) : Prop :=
  ∀ i, 0 ≤ o i ∧ o i + W ≤ m

def box (m : ℕ) (s : Fin g) (o : Lattice) (W : ℕ) : Support m g :=
  univ.filter fun x => x.2 = s ∧ ∀ i, o i ≤ idx x.1 i ∧ idx x.1 i < o i + W

@[simp] theorem mem_box {x : Record m g} : x ∈ box m s o W ↔
    x.2 = s ∧ ∀ i, o i ≤ idx x.1 i ∧ idx x.1 i < o i + W := by simp [box]

theorem Inside.idx_encode (ho : Inside m W o)
    (hv : ∀ i, o i ≤ v i ∧ v i < o i + W) : idx (encode m v) = v := by
  apply Fermion.idx_encode
  intro i
  have := ho i
  have := hv i
  omega

theorem Inside.encode_mem (ho : Inside m W o) (s : Fin g)
    (hv : ∀ i, o i ≤ v i ∧ v i < o i + W) : (encode m v, s) ∈ box m s o W := by
  rw [mem_box, ho.idx_encode hv]
  exact ⟨rfl, hv⟩

def location (o : Lattice) (a : Grid r) : Lattice := fun i => o i + (a i).val

theorem location_injective (o : Lattice) : Function.Injective (@location r o) := by
  intro a b h
  funext i
  have he := congrFun h i
  simp only [location, add_right_inj, Nat.cast_inj] at he
  exact Fin.ext he

theorem location_inside (o : Lattice) (a : Grid W) (i : Fin 3) :
    o i ≤ location o a i ∧ location o a i < o i + W := by
  unfold location
  have := (a i).isLt
  omega

theorem Inside.card (ho : Inside m W o) (s : Fin g) : (box m s o W).card = W ^ 3 := by
  rw [← grid_card, ← Finset.card_univ]
  symm
  refine Finset.card_bij (fun a _ => (encode m (location o a), s))
    (fun a _ => ho.encode_mem s (location_inside o a)) ?_ ?_
  · intro a _ b _ h
    apply location_injective o
    have he := congrArg (fun x : Record m g => idx x.1) h
    change idx (encode m _) = idx (encode m _) at he
    rwa [ho.idx_encode (location_inside o a), ho.idx_encode (location_inside o b)] at he
  · rintro ⟨x, t⟩ hx
    obtain ⟨rfl, hh⟩ := mem_box.mp hx
    let a : Grid W := fun i => ⟨(idx x i - o i).toNat, by
      have h : o i ≤ idx x i ∧ idx x i < o i + W := hh i
      omega⟩
    refine ⟨a, mem_univ _, Prod.ext ?_ rfl⟩
    apply Model.idx_injective m
    change idx (encode m _) = idx x
    rw [ho.idx_encode (location_inside o a)]
    funext i
    have h : o i ≤ idx x i ∧ idx x i < o i + W := hh i
    simp only [location, a]
    omega

theorem box_disjoint (m : ℕ) (s : Fin g) (h : ∃ i, o i + W ≤ u i ∨ u i + W ≤ o i) :
    Disjoint (box m s o W) (box m s u W) := by
  refine Finset.disjoint_left.mpr fun x hx hy => ?_
  obtain ⟨i, hi⟩ := h
  have := (mem_box.mp hx).2 i
  have := (mem_box.mp hy).2 i
  omega

def adjacent (o : Lattice) (W : ℕ) : Lattice := fun i => o i + if i = 0 then W else 0

theorem box_adjacent_disjoint (m : ℕ) (s : Fin g) (o : Lattice) (W : ℕ) :
    Disjoint (box m s o W) (box m s (adjacent o W) W) :=
  box_disjoint _ _ ⟨0, Or.inl (by simp [adjacent])⟩

theorem adjacent_nonzero {p : Model.Parameters} {t : ℝ}
    (h : transferElement p t v (packet (box m s o W)) (packet (box m s (adjacent o W) W)) ≠ 0) :
    v 0 ≠ 0 ∧ (v 0).natAbs < 2 * W := by
  obtain ⟨a, b, ha, hb, _, he⟩ := transfer_nonzero h
  have h₁ := (mem_box.mp (packet_mem ha)).2 0
  have h₂ := (mem_box.mp (packet_mem hb)).2 0
  simp only [adjacent, ite_true, he, Pi.add_apply] at h₁ h₂
  omega

end CoulombDynamics.Fermion
