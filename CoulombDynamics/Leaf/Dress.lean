module

public import CoulombDynamics.Leaf.WalkClosed
public import CoulombDynamics.Leaf.WalkSyntax

/-!
# A linear scan of insertion controls

Each valid control attaches one inverse path and skips the unused
suffix of its choice. The recursion consumes exactly one control per
round, independently of the bit pattern.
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

def choice (d i : ℕ) := (P.ctrl i).val % (d+1)

theorem choice_le (d i : ℕ) : P.choice d i ≤ d :=
  Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos d))

section
variable [Fintype α] (s : ℕ) (p : Parameters) (z : α → Marker) (κ D : ℝ)

def dress (a : ℕ) : (d i skip : ℕ) → Walk m α → Walk m α
  | 0, _, _, W => W
  | d+1, i, skip, W =>
    let j := P.choice d i
    let v := a+(d-j)
    let K := P.inverse s p z κ D v j
    let child := if skip = 0 then K.bracket W (P.tag v) else W
    let result := dress a d (i+1) (if skip = 0 then j else skip-1) child
    if skip = 0 then P.average d i result else result

def core (a i d : ℕ) : Walk m α :=
  let j := P.choice d i
  let v := a+(d-j)
  P.average d i (P.dress s p z κ D a d (i+1) j (P.retained s p z κ D v j))

theorem dress_skip (a d i j : ℕ) (hj : j ≤ d) (W : Walk m α) :
    P.dress s p z κ D a d i j W = P.dress s p z κ D a (d-j) (i+j) 0 W := by
  induction j generalizing d i with
  | zero => simp
  | succ j ih =>
    cases d with
    | zero => omega
    | succ d =>
      rw [dress]
      simp only [Nat.succ_ne_zero,ite_false,Nat.sub_zero,Nat.succ_sub_succ_eq_sub]
      rw [ih d _ (by omega)]
      rw [show i+1+j = i+(j+1) by omega]

end
end Pattern
end CoulombDynamics.Leaf
