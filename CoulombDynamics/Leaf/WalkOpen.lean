module

public import CoulombDynamics.Leaf.Pattern

/-!
# Cache semantics of an open chain

From the outermost stage to the innermost one, address order
runs opposite to assignment order. At each level the new collision
occurs on exactly one side of the recursive walk.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator

open CoulombDynamics.Model CoulombDynamics.Frame
open scoped Classical


namespace Pattern
open Walk Slots

variable {α σ V : Type*} {n m g s J q k j : ℕ} {pack : Label n σ → V} {t : Finset V}
  (P : Pattern α J q) (L : Lookup α pack t)


section
variable [Fintype α] (s : ℕ) (p : Parameters) (z : α → Marker) (κ D : ℝ)

def first (a v : ℕ) : Walk m α :=
  (hit s p κ (2*D*rise v) true z (P.pair a) a).pass κ (2*radius D (bandScale v))

def nextBand (a b u v : ℕ) (W : Walk m α) : Walk m α :=
  let left := W.band κ (radius D (bandScale u))
  let right := (hit s p κ (window D (rise u) (rise v)) true z (P.pair a) b).pass κ
    ((window D (bandScale u) (bandScale v))^2)
  (left.bracket right (P.dir b)).pass κ (2*radius D (bandScale v))

def raw (a : ℕ) : (k b v : ℕ) → Walk m α
  | 0, _, v => P.first s p z κ D a v
  | k+1, b, v =>
    let u := (P.band b).val % J
    (P.nextBand s p z κ D (a+(k+1)) b u v
      (raw a k (b+1) u)).times (pay (binarySize J) J (P.band b).val)

end

variable [Fintype α] (p : Parameters) (S : Charges σ) {κ D : ℝ}
  (hm : 1 ≤ m) (hκ : 4 ≤ κ * p.side^2) (hD : 1 ≤ D) (hJ : 1 ≤ J)
  (hc : Covers (energy κ : Config n m g → ℝ) D J) (hs : 8 ≤ s)

include hs

theorem first_realizes (a b v : ℕ) (he : L.available (P.pair a)) :
    Realizes L (P.first s p (L.marker S) κ D a v)
      (startPath (g:=g) p S hm hκ hD J (L.edge (P.pair a)) v)
      (P.openCoins a b 0) (exposed a b 0) s 1 := by
  unfold startPath first
  apply Realizes.cast
  have hw := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (by norm_num : (1 : ℝ) ≤ 2) hD) (rise_ge v)
  have h := (hit_window (g:=g) p S hm hs he a hκ hw).lowShrink (rise_first D v)
  have h' := (h.unused (Fin.elim0 : Fin 0 → Stage m J)).rename (Equiv.prodComm _ _)
  apply (h'.footprint (T:=exposed a b 0) (fun _ hi => .inl hi)).observe
  intro r
  exact Prod.ext rfl (Subsingleton.elim _ _)

theorem next_realizes {a b v u : ℕ} (hab : a < b) {X : Op n m g}
    {B : OpenPath m J k (energy κ) D X u} {W : Walk m α}
    (h : Realizes L W B (P.openCoins a (b+1) k) (exposed a (b+1) k) s (k+1))
    (he : L.available (P.pair (a+(k+1)))) :
    Realizes L (P.nextBand s p (L.marker S) κ D (a+(k+1)) b u v W)
      (appendBand p S hm hκ hD hJ B (L.edge (P.pair (a+(k+1)))) v)
      (fun r => (P.dir b,P.openCoins a (b+1) k r,r b))
      (exposed a b (k+1)) s (k+1+1) := by
  unfold appendBand nextBand
  apply Realizes.cast
  apply Realizes.relax
  apply Realizes.pass
  have h₁ := h.band (band_radius_pos hD u)
  have h₂ := (hit_window (g:=g) p S hm hs he b hκ
    (window_ge_one hD (rise_ge u) (rise_ge v))).lowShrink (rise_window hD u v)
  have hd : ∀ i, i ∈ exposed a (b+1) k → i ∈ ({b} : Set ℕ) → False := by
    simp only [exposed,Set.mem_union,Set.mem_singleton_iff,Set.mem_Ico]
    intros
    omega
  refine (h₁.bracket h₂ (P.reads_open _ _ _) (fun h => h b rfl) hd (P.dir b)).footprint ?_
  intro i hi
  simp only [exposed,Set.mem_union,Set.mem_singleton_iff,Set.mem_Ico] at hi ⊢
  omega

theorem raw_realizes (a k b v : ℕ) (hab : a < b) (he : P.Ready L a (k+1)) :
    Realizes L (P.raw s p (L.marker S) κ D a k b v)
      (rawPath p S hm hκ hD hJ hc k (P.edges L a (k+1)) v)
      (P.openCoins a b k) (exposed a b k) s (k+1) := by
  induction k generalizing b v with
  | zero =>
    rw [raw,rawPath]
    exact P.first_realizes L p S hm hκ hD hs a b v (he _ le_rfl (by omega))
  | succ k ih =>
    let : NeZero J := ⟨by omega⟩
    rw [raw,rawPath]
    change Realizes L _
      (appendPath p S hm hκ hD hJ hc
        (rawPath p S hm hκ hD hJ hc k
          ((Fin.appendEquiv (k+1) 1).symm (P.edges L a (k+1+1))).1)
        (((Fin.appendEquiv (k+1) 1).symm (P.edges L a (k+1+1))).2 0) v) _ _ _ _
    rw [edges,fetch.split]
    unfold appendPath
    apply Realizes.cast
    refine Realizes.observe (D:=P.openCoins a b (k+1)) ?_ (P.push a b k)
    apply Realizes.rename
    apply Realizes.binary
    apply P.next_realizes L p S hm hκ hD hJ hs hab
    · exact ih (b+1) _ (by omega) (fun i hi hk => he i hi (by omega))
    · exact he _ (by omega) (by omega)

end Pattern
end CoulombDynamics.Leaf
