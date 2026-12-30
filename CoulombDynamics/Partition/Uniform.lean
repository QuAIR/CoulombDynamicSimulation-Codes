module

public import CoulombDynamics.Partition.Law

/-!
# Exact finite uniform samples

The image of a surjective additive evaluation map has uniform law, by
translation invariance. A restriction of a uniform function also has
uniform law. These facts let us prove local laws without counting the
fibers of each restricted sample separately.
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.Seed

open Finset
open scoped Classical BigOperators

variable {X Y A B V : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

def Uniform (u : X → A) : Prop := ∀ f : A → ℝ, (𝔼 x, f (u x)) = 𝔼 a, f a

theorem Uniform.equiv (e : X ≃ A) : Uniform e :=
  fun f => Fintype.expect_equiv e _ f (fun _ => rfl)

theorem Uniform.comp {u : X → A} {v : A → B} (hv : Uniform v) (hu : Uniform u) :
    Uniform (fun x => v (u x)) :=
  fun f => (hu (fun a => f (v a))).trans (hv f)

theorem Uniform.fst (X Y : Type*) [Fintype X] [Fintype Y] [Nonempty Y] :
    Uniform (Prod.fst : X × Y → X) := by
  intro f
  rw [← univ_product_univ, expect_product]
  simp

theorem Uniform.pair {u : X → A} {v : Y → B} (hu : Uniform u) (hv : Uniform v) :
    Uniform (fun p : X × Y => (u p.1, v p.2)) := by
  intro f
  rw [← univ_product_univ, expect_product, ← univ_product_univ, expect_product]
  have hb (x : X) := hv (fun b => f (u x, b))
  simp_rw [hb]
  exact hu (fun a => 𝔼 b, f (a, b))

theorem Uniform.additive [AddGroup X] [AddGroup A] (u : X → A)
    (ha : ∀ x y, u (x + y) = u x + u y) (hs : Function.Surjective u) :
    Uniform u := by
  intro f
  have ht (a : A) : (𝔼 x, f (u x + a)) = 𝔼 x, f (u x) := by
    obtain ⟨y, rfl⟩ := hs a
    exact Fintype.expect_equiv (Equiv.addRight y) _ _ fun x => by rw [← ha]; rfl
  have hu (x : X) : (𝔼 a, f (u x + a)) = 𝔼 a, f a :=
    Fintype.expect_equiv (Equiv.addLeft (u x)) _ _ fun _ => rfl
  calc
    _ = 𝔼 a, 𝔼 x, f (u x + a) := by simp_rw [ht, Fintype.expect_const]
    _ = 𝔼 x, 𝔼 a, f (u x + a) := expect_comm ..
    _ = _ := by simp_rw [hu, Fintype.expect_const]

/-- Apply a bijection independently in every coordinate of two arrays. -/
def parallel (V : Type*) (e : X × Y ≃ A × B) :
    (V → X) × (V → Y) ≃ (V → A) × (V → B) where
  toFun f := (fun v => (e (f.1 v, f.2 v)).1, fun v => (e (f.1 v, f.2 v)).2)
  invFun f := (fun v => (e.symm (f.1 v, f.2 v)).1, fun v => (e.symm (f.1 v, f.2 v)).2)
  left_inv f := by ext v <;> simp
  right_inv f := by ext v <;> simp

variable [Fintype V] [DecidableEq V]

theorem Uniform.restrict (S : Finset V) (A : Type*) [Fintype A] [Nonempty A] :
    Uniform (fun f : V → A => fun v : S => f v.val) :=
  (Uniform.fst _ _).comp (Uniform.equiv
    (Equiv.piEquivPiSubtypeProd (fun v => v ∈ S) (fun _ => A)))

theorem Uniform.map_points (e : X ≃ A) : Uniform (fun f : V → X => fun v => e (f v)) :=
  Uniform.equiv (Equiv.arrowCongr (Equiv.refl V) e)

/-- A local-law certificate from the uniformity of all restricted samples. -/
theorem localLaw_of_restrict {b n : ℕ} [NeZero b] {C : X → V → ZMod b}
    (h : ∀ S : Finset V, S.card ≤ n → Uniform (fun x => fun v : S => C x v.val)) :
    ColorWord.LocalLaw C n := by
  intro S hS f hf
  let extend := fun c : S → ZMod b => fun v : V => if hv : v ∈ S then c ⟨v, hv⟩ else 0
  have he (c : V → ZMod b) : f (extend (fun v => c v.val)) = f c :=
    hf _ _ fun v hv => by simp [extend, hv]
  have ht := (h S hS (fun c => f (extend c))).trans
    ((Uniform.restrict S (ZMod b)) (fun c => f (extend c))).symm
  simpa only [he] using ht

end CoulombDynamics.Partition.Seed
