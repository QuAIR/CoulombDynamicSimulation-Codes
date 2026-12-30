module

public import CoulombDynamics.Leaf.Draw

/-!
# Selectors on groups of physical records

A catalog handles one or two labels per slot, with no change to the
number of local positions. The inherited multiplier from the tree is
applied according to the packed cardinality, including singleton terms.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Frame CoulombDynamics.Model

structure Catalog (β V : Type*) where
  pack : β → V
  side : β → Bool
  decode : V → Bool → Option β
  correct : ∀ b r x, decode b r = some x ↔ pack x = b ∧ side x = r
  fallback : β

namespace Catalog

variable {β V : Type*} {q W w n m g f J : ℕ} {σ : Type*}

def single (default : β) : Catalog β β where
  pack := id
  side _ := false
  decode x i := if i then none else some x
  correct b r x := by cases r <;> simp [eq_comm]
  fallback := default

def lookup (C : Catalog β V) (e : Fin W ↪ V) (s : Finset (Fin W)) (hs : s.card ≤ q+1) :
    Lookup (Position q) C.pack (s.map e) :=
  Lookup.positions C.fallback C.side C.decode C.correct (rosterOrder e s)
    (by rwa [Finset.card_map])

variable [Fintype σ] [DecidableEq σ] [DecidableEq V]
  (C : Catalog (Label n σ) V) (e : Fin W ↪ V)

def generator (f : ℕ) (F : GeneratorTable n m g σ) (t : ℝ) :=
  activeSum e f (fun s => cluster C.pack s F t)

omit [DecidableEq σ] in
theorem size {F : GeneratorTable n m g σ} {slots q : ℕ} {T ξ : ℝ}
    (h : Dense slots q ξ T F) (t : ℝ) (s : Finset V) (hn : cluster C.pack s F t ≠ 0) :
    1 ≤ s.card ∧ s.card ≤ q+1 := by
  obtain ⟨r,hr,hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  have hb := h.size r t hz
  rw [← (Finset.mem_filter.mp hr).2]
  have hne : r.Nonempty := Finset.card_pos.mp (by omega)
  exact ⟨Finset.card_pos.mpr (hne.image _), Finset.card_image_le.trans hb.2⟩

omit [DecidableEq σ] in
theorem empty {F : GeneratorTable n m g σ} {slots q : ℕ} {T ξ : ℝ}
    (h : Dense slots q ξ T F) (t : ℝ) : cluster C.pack ∅ F t = 0 := by
  by_contra hn
  have := (C.size h t ∅ hn).1
  simp at this

variable (p : Parameters) (S : Charges σ) {κ t : ℝ} (hm : 1 ≤ m)
  (hN : 1 ≤ recordCount n σ) (hW : f*W ≤ 8*recordCount n σ) (hw : W ≤ w)

def bare (hq : 1 ≤ q) (κ t : ℝ) :
    Scaled (Config n m g) (GroupPaths w q (BarePaths m q)) (groupCost w q (bareCost m q))
      (C.generator e f (bareTerms p S κ) t) := by
  classical
  have h := bareTerms_dense (n := n) (g := g) p S κ hq hN hm zero_lt_one 0
  let P (s : Finset (Fin W)) (hs : s.card ≤ q+1) :=
    bareBlock (g := g) p S (C.lookup e s hs) hm hN κ t
  exact groupBlock e (fun s hs => (P s hs).cast (by rw [Finset.card_map]) rfl)
    hN (bareCost_pos _ _) hW hw (C.size h t)

variable (hκ : 4 ≤ κ * p.side^2) (hq : 32 ≤ q) (hJ : 1 ≤ J)
  (hc : Covers (energy κ : Config n m g → ℝ) (chosenScale (recordCount n σ) m J q) J)

def rotation (ht : t ∈ Set.Icc (0:ℝ) 1) :
    Scaled (Config n m g) (GroupPaths w q (Paths m J q)) (groupCost w q (2*q))
      (C.generator e f (rotationTerms p S κ (chosenScale (recordCount n σ) m J q) q) t) := by
  classical
  have h := rotationTerms_dense p S hκ (chosenScale_ge hN hJ m q) hc hJ hN
    (by norm_num) (by norm_num) (chosenScale_condition _ _ _ _)
  let P (s : Finset (Fin W)) (hs : s.card ≤ q+1) :=
    rotationBlock p S (C.lookup e s hs) hm hκ hN hq hJ hc ht
  exact groupBlock e (fun s hs => (P s hs).cast (by rw [Finset.card_map]) rfl)
    hN (by positivity) hW hw (C.size h t)

def central (t : ℝ) :
    Scaled (Config n m g) (GroupPaths w q (Paths m J q)) (groupCost w q (2*q))
      (C.generator e f (centralTerms p S κ (chosenScale (recordCount n σ) m J q) q) t) := by
  classical
  have h := centralTerms_dense p S hκ (chosenScale_ge hN hJ m q) hc hJ hN
    (by norm_num) (by norm_num) (chosenScale_condition _ _ _ _) 0
  let P (s : Finset (Fin W)) (hs : s.card ≤ q+1) :=
    centralBlock p S (C.lookup e s hs) hm hκ hN hq hJ hc t
  exact groupBlock e (fun s hs => (P s hs).cast (by rw [Finset.card_map]) rfl)
    hN (by positivity) hW hw (C.size h t)

end Catalog
end CoulombDynamics.Leaf
