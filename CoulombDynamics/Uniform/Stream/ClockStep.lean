module

public import CoulombDynamics.Uniform.Stream.ClockRound

/-!
# Fixed clock kernels for regular and irregular schedules

Regular cuts are addressed by one multiplication by the cut number.
Irregular cuts use one accumulated integer. Both variants return the
rounded start and stop times for the two free rotations.
-/

@[expose] public section
namespace CoulombDynamics.Uniform.Clock

open Machine Model CoulombDynamics.Frame

inductive Reg
  | prev | gap | half
  deriving DecidableEq, Fintype

def args (a x y : ℕ) : Reg → ℕ
  | .prev => x
  | .gap => y
  | .half => 2^a

def sum : Expr Reg := .binary .add (.get .prev) (.get .gap)

def nearest (x : Expr Reg) : Expr Reg :=
  .binary .div (.binary .add x (.get .half)) (.binary .mul (.get .half) (.lit 2))

def update : Reg → Expr Reg
  | .prev => sum
  | .gap => nearest (.get .prev)
  | .half => nearest sum

def locate : Reg → Expr Reg
  | .prev => .binary .mul (.get .prev) (.get .gap)
  | i => .get i

def clockWidth (L b a : ℕ) := L+(b+a+1)+1

def run (L b a x y : ℕ) :=
  tick update (Machine.width update (clockWidth L b a)) (args a x y)

def regular (L b a i y : ℕ) :=
  let w := clockWidth L b a
  let t := tick locate (Machine.width locate w) (args a i y)
  tick update (Machine.width update w) t

variable {a b k x y L : ℕ} {t h : ℝ}

theorem clock_half (L b a : ℕ) : 2^a ≤ 2^clockWidth L b a :=
  Nat.pow_le_pow_right (by decide) (by unfold clockWidth; omega)

theorem Acc.bound (u : Acc (b+a+1) t k x) (ht : t ≤ 2^L) (hk : k ≤ 2^a) :
    x ≤ 2^clockWidth L b a := by
  have h₁ := mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ (2:ℝ)^(b+a+1))
  have h₂ : (k:ℝ) ≤ 2^(L+(b+a+1)) := by
    exact_mod_cast hk.trans (Nat.pow_le_pow_right (by decide) (by omega : a ≤ L+(b+a+1)))
  have h₃ := (abs_le.mp u.close).1
  have h : (x:ℝ) ≤ 2^clockWidth L b a := by
    rw [clockWidth,pow_succ,pow_add]
    rw [pow_add] at h₂
    linarith
  exact_mod_cast h

theorem args_bound (hx : x ≤ 2^clockWidth L b a) (hy : y ≤ 2^clockWidth L b a) :
    ∀ i, args a x y i ≤ 2^clockWidth L b a := by
  intro i
  have := clock_half L b a
  cases i <;> assumption

theorem run_eq (hx : x ≤ 2^clockWidth L b a) (hy : y ≤ 2^clockWidth L b a) :
    run L b a x y .prev = x+y ∧
    run L b a x y .gap = rounded a x ∧ run L b a x y .half = rounded a (x+y) := by
  rw [run,tick_eq _ (args_bound hx hy)]
  exact ⟨rfl,rfl,rfl⟩

theorem regular_eq (hx : k ≤ 2^a) (hy : y ≤ 2^clockWidth L b a) :
    regular L b a k y = run L b a (k*y) y := by
  dsimp only [regular]
  rw [tick_eq _ (args_bound (hx.trans (clock_half L b a)) hy)]
  have h : step locate (args a k y) = args a (k*y) y := by
    funext j
    cases j <;> rfl
  rw [h]
  rfl

structure Outputs (b a k : ℕ) (t h : ℝ) (v : Reg → ℕ) : Prop where
  acc : Acc (b+a+1) (t+h) (k+1) (v .prev)
  left : |t-gridValue b (v .gap)| ≤ unitError b
  right : |-(t+h)-gridValue b (-(v .half:ℤ))| ≤ unitError b

theorem advance (u : Acc (b+a+1) t k x) (ht : t+h ≤ 2^L)
    (v : DyadicSample (b+a+1) h) (hh : 0 ≤ h) (hk : k < 2^a) :
    Outputs b a k t h (run L b a x v.code.toNat) := by
  have h₁ := u.bound (by linarith : t ≤ 2^L) hk.le
  have h₂ := input v hh
  have h₃ := h₂.bound (by linarith [u.positive] : h ≤ 2^L) (Nat.two_pow_pos a)
  obtain ⟨hr,hl,hs⟩ := run_eq h₁ h₃
  have hu := u.add h₂
  constructor
  · rw [hr]
    exact hu
  · rw [hl]
    exact u.round hk.le
  rw [hs]
  exact (negate (hu.sample hk)).close

theorem random_access (v : DyadicSample (b+a+1) h) (hh : 0 ≤ h)
    (hk : k < 2^a) (ht : k*h+h ≤ 2^L) :
    Outputs b a k (k*h) h (regular L b a k v.code.toNat) := by
  have hk' : 0 ≤ (k:ℝ)*h := by positivity
  have hy := (input v hh).bound (by linarith : h ≤ 2^L) (Nat.two_pow_pos a)
  rw [regular_eq hk.le hy]
  exact advance (repeated v hh k) ht v hh hk

/-- Last instruction batch for the two signed free rotations. The
magnitudes share the clamped kinetic coefficient. The signs are fixed
by their respective positions on the two sides of the middle call. -/
def multiply : Reg → Expr Reg
  | .prev => .get .prev
  | i => .binary .mul (.get i) (.binary .sub (.get .prev) (.lit 1))

def multipliers (v : Reg → ℕ) (f : ℤ) : Reg → ℕ
  | .prev => f.toNat
  | i => v i

def productBits (b : ℕ) := 2*b+6

def magnitudes (b : ℕ) (v : Reg → ℕ) (f : ℤ) :=
  tick multiply (Machine.width multiply (productBits b)) (multipliers v f)

def fixed := factor update + factor locate + 7*factor multiply + 5

def time := instructions update 1 + instructions locate 1 + instructions multiply 1 + 5

def space (w : ℕ) :=
  storage update w + storage locate w + factor multiply*(productBits w+1) + 5*(w+1)

theorem costs (w : ℕ) :
    time ≤ fixed ∧ space w ≤ fixed * (w+1) := by
  obtain ⟨h₁,h₂⟩ := Machine.costs update 1 w
  obtain ⟨h₃,h₄⟩ := Machine.costs locate 1 w
  have h₅ := (Machine.costs multiply 1 w).1
  have h₆ : factor multiply*(productBits w+1) ≤ 7*factor multiply*(w+1) := by
    rw [Nat.mul_comm 7,Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (by unfold productBits; omega)
  simp only [time,fixed,space,Nat.add_mul]
  omega

theorem multiplication_cost (L b a : ℕ) :
    instructions update 1 + instructions locate 1 + instructions multiply 1 + 5 = time ∧
    let w := clockWidth L b a
    storage update w + storage locate w + storage multiply (productBits b) + 5*(w+1) ≤
      space w := by
  refine ⟨rfl,Nat.add_le_add_right (Nat.add_le_add_left ?_ _) _⟩
  exact (Machine.costs multiply 1 _).2.trans
    (Nat.mul_le_mul_left _ (by unfold productBits clockWidth; omega))

end CoulombDynamics.Uniform.Clock
