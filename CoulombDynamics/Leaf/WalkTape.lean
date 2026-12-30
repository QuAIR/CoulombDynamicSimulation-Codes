module

public import CoulombDynamics.Leaf.Pattern
public import CoulombDynamics.Leaf.WalkWord

/-!
# Restoring the prefix of a fixed-width tape

The active suffix of the tape carries a homogeneous path. Its
prefix can be returned verbatim since no slot in it was written.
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

variable {σ V : Type*} {n m g s J q k N : ℕ} {pack : Label n σ → V} {t : Finset V}
  (P : Pattern (Position q) J q) (L : Lookup (Position q) pack t)

def token (r : Reel m) (i : ℕ) : Token m J q := (P.pair i,P.ctrl i,P.tagged r i)
def tape (r : Reel m) := fetch (P.token r) 0 q

theorem restored (hk : k ≤ q) (r : Reel m) :
    extendTapes m J q k hk (fetch (P.token r) 0 (q-k),
      interleave m J q k (fetch P.pair (q-k) k,P.coins (q-k) k (q-k) k r)) = P.tape r := by
  suffices aux : ∀ {j} (hj : j+k = q),
      Equiv.arrowCongr (finCongr hj) (Equiv.refl _) (Fin.appendEquiv j k
        (fetch (P.token r) 0 j,fetch (P.token r) j k)) = P.tape r by
    exact aux (Nat.sub_add_cancel hk)
  intro j hj
  have he : Fin.appendEquiv j k (fetch (P.token r) 0 j,fetch (P.token r) j k) =
      fetch (P.token r) 0 (j+k) := by simpa using fetch.append (P.token r) 0 j k
  rw [he]
  funext i
  exact congrArg (P.token r) rfl

variable {W : Walk m (Position q)} {a : ℝ} {X : Op n m g}
    {B : Scaled _ (Assignment (Position q) k × Coins m J q k) a X}

theorem realizes_extend (hk : k ≤ q)
    (h : Realizes L W B (fun r => (fetch P.pair (q-k) k,P.coins (q-k) k (q-k) k r))
      (Set.Ico (q-k) (q-k+k)) s k) :
    Realizes L W (B.extendTapes hk) P.tape (Set.Ico 0 q) s k := by
  unfold Scaled.extendTapes
  refine Realizes.observe ?_ (P.restored hk)
  apply Realizes.rename
  have ht := h.rename (interleave m J q k)
  refine (ht.keep (fun r => fetch (P.token r) 0 (q-k)) ?_).footprint ?_
  · intro r u hb
    funext i
    simp only [fetch,Nat.zero_add,token,tagged,address,
      hb i.val (fun hi => Nat.not_le.mpr i.isLt hi.1)]
  · intro i hi
    exact ⟨Nat.zero_le _,hi.2.trans_eq (Nat.sub_add_cancel hk)⟩

end Pattern
end CoulombDynamics.Leaf
