module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Leaf.DirectLoad

/-!
# Address and spectator identities for a loaded query

Reading the selected wires gives the exact local input. Changing
momenta at selected positions and modifying the shell fields preserve
every wire outside the arithmetic query.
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



namespace Direct

variable {H R : ℕ} {u δ : ℝ} {h : 0 < r.beta}

namespace Guide
variable (c : Guide z r n m q s R)
  (x : Config n m g) (i : Fin (2^d)) (j : Fin (2^s)) (a : Rates.Path z (r.records n) n m q)

def input (n m g : ℕ) (i : Fin (2^d)) :=
  (records n (recordCode m g)).trans (Query.stamp _ (digits d i.val))

def image (g : ℕ) (i : Fin (2^d)) :=
  (packBits (input n m g i) (read z n m q s r)).trans (c.stage g d).inject

def record (n m g : ℕ) (R : ℕ) (f : Request (r.records n) q) (i : Fin (2^d)) :
    Config n m g → Bits (Store m g q R ⊕ Fin d) :=
  fun y => Sum.elim (store r R y f) (digits d i.val)

theorem image_eq :
    c.image g i (x,j,a) =
      Dock.state (Cache.clear (electrons n r c.fits) (records n (recordCode m g) x)
        (key n r (request a))) (digits d i.val)
        ((read z n m q s r).symm (j,a)) (Function.uncurry (key n r (request a)))
        (store r R x (request a)) := by
  change (c.stage g d).inject (Sum.elim (Sum.elim (records n (recordCode m g) x)
    (digits d i.val)) ((read z n m q s r).symm (j,a))) = _
  rw [stage_eq]
  simp only [layout, draw, Equiv.apply_symm_apply, cache_eq]

theorem project :
    c.image g i (x,j,a) ∘ c.tap g d =
      Sum.elim (record n m g R (r:=r) (request a) i x) ((read z n m q s r).symm (j,a)) := by
  rw [image_eq]
  exact Dock.project _ _ _ _ _ _ _

theorem outside {y : Config n m g} {a' : Rates.Path z (r.records n) n m q}
    (hr : Respects (table n r).pack (((request a).selected (r.records n)).map (roster n r)) x y)
    (hk : request a' = request a) :
    rest (c.tap g d) (c.image g i (x,j,a)) = rest (c.tap g d) (c.image g i (y,j,a')) := by
  rw [image_eq,image_eq,hk,clear_eq n r c.fits (request a) hr]
  exact Dock.outside _ _ _ _ _ _

abbrev direction (z : FinalTime.Stage) (r : ScalarSample p T b) (n m g q d s R : ℕ) :=
  fullMask z m (bandsNeeded n m) q s (r.records n) (Store m g q R ⊕ Fin d)

theorem reverse :
    Mask.act (RawScheme.mask (c.tap g d) (direction z r n m g q d s R)) (c.image g i (x,j,a)) =
      c.image g i (x,j,toggleGroup (toggle z m (bandsNeeded n m) q) a) := by
  rw [RawScheme.mask_act]
  apply bits_ext (c.tap g d)
  · rw [overwrite_comp,project,project]
    let y := record n m g R (r:=r) (request a) i x
    exact pack_mask z m (bandsNeeded n m) q s (r.records n)
      (Function.Embedding.refl _) y j a
  · rw [rest_overwrite]
    exact c.outside x i j a ⟨fun _ => rfl,fun _ _ => rfl⟩ rfl

end Guide
end Direct
end CoulombDynamics.Leaf
