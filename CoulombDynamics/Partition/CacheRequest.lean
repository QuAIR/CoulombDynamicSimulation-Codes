module

public import CoulombDynamics.Partition.CacheArithmetic

/-!
# A single five-register request decoder

The input fields are Q, S, the cache depth, the remaining warm levels
and a flat cell number. The output fields are the skip flag, width,
forward cell, inverse cell and unchanged warm count. Neither the input
nor the program contains a row of precomputed requests.
-/

@[expose] public section

namespace CoulombDynamics.Partition.WidthCache.Generator

open Schedule CoulombDynamics.Uniform.Machine
set_option maxHeartbeats 640000

def order : Term := .get 0
def slots : Term := .get 1
def depth : Term := .get 2
def warm : Term := .get 3
def index : Term := .get 4

def side : Term := times (plus depth (.lit 1)) (.lit 4)
def forward : Term := quo index side
def inverse : Term := quo (rem index side) (.lit 4)
def delta : Term := rem (rem index side) (.lit 4)

def origin (H : ℕ) (f i : Term) : Term :=
  let n := 2*(H+1)
  let a := power (plus order (.lit 3)) f n
  let b := power (.lit 4) i n
  let c := power (times (.lit 2) order) (plus f i) n
  quo (times (times slots a) b) c

def live (H : ℕ) : Term :=
  smaller slots (larger (.lit 1) (plus (origin H forward inverse) delta))

def bump (x : Term) : Term := .select warm x (plus x (.lit 1))

def narrower (x : Term) : Term :=
  .select warm x (smaller x
    (roundedUp (times (plus order (.lit 3)) x) (times (.lit 2) order)))

def thin (x : Term) : Term :=
  .select warm x (smaller x (roundedUp (times (.lit 2) x) order))

def locate (H : ℕ) (f i x : Term) : Term :=
  plus (plus (smaller (.lit 3) (minus x (origin H f i)))
      (times (.lit 4) (smaller depth i)))
    (times side (smaller depth f))

def skip (x : Term) : Term :=
  .select warm (.lit 0) (.binary .lt x (times (times order order) order))

def program (H : ℕ) : Reg → Term :=
  ![skip (live H),live H,locate H (bump forward) inverse (narrower (live H)),
    locate H forward (bump inverse) (thin (live H)),warm]

def input (Q S D w j : ℕ) : Reg → ℕ := ![Q,S,D,w,j]

def decode (D : ℕ) (y : Reg → ℕ) : Request D :=
  if hy : y 0 = 0 ∧ y 2 < capacity D ∧ y 3 < capacity D then
    .add (y 4) (y 1) ⟨y 2,hy.2.1⟩ ⟨y 3,hy.2.2⟩
  else .zero

variable {Q S D w H : ℕ} {j : Index D} {x : Reg → ℕ} {f i : Term}

theorem origin_eq (hx : x 0 = Q) (hy : x 1 = S)
    (hf : f.eval x ≤ H+1) (hi : i.eval x ≤ H+1) :
    (origin H f i).eval x = center Q S (f.eval x) (i.eval x) := by
  simp only [origin,div_eq,mul_eq,power_eq,add_eq,order,slots,Expr.eval,hx,hy,
    min_eq_right (show f.eval x ≤ 2*(H+1) by omega),
    min_eq_right (show i.eval x ≤ 2*(H+1) by omega),
    min_eq_right (show f.eval x + i.eval x ≤ 2*(H+1) by omega)]
  rfl

theorem forward_eq (Q S w : ℕ) (j : Index D) :
    forward.eval (input Q S D w j.val) = ((number D).symm j).1.val := rfl

theorem inverse_eq (Q S w : ℕ) (j : Index D) :
    inverse.eval (input Q S D w j.val) = ((number D).symm j).2.1.val := rfl

theorem delta_eq (Q S w : ℕ) (j : Index D) :
    delta.eval (input Q S D w j.val) = ((number D).symm j).2.2.val := rfl

theorem live_eq (hD : D ≤ H) (Q S w : ℕ) (j : Index D) :
    (live H).eval (input Q S D w j.val) = WidthCache.width Q S ((number D).symm j) := by
  have hf := ((number D).symm j).1.isLt
  have hi := ((number D).symm j).2.1.isLt
  rw [live,smaller_eq,larger_eq,add_eq,
    origin_eq (Q:=Q) (S:=S) rfl rfl (by rw [forward_eq]; omega) (by rw [inverse_eq]; omega),
    forward_eq,inverse_eq,delta_eq]
  rfl

theorem bump_eq (x : Reg → ℕ) (f : Term) :
    (bump f).eval x = count (x 3) (f.eval x) := rfl

theorem narrower_eq (x : Reg → ℕ) (a : Term) :
    (narrower a).eval x = nextF (x 0) (x 3) (a.eval x) := by
  simp only [narrower,Expr.eval,smaller_eq,roundedUp_eq,mul_eq,add_eq]
  rfl

theorem thin_eq (x : Reg → ℕ) (a : Term) :
    (thin a).eval x = nextI (x 0) (x 3) (a.eval x) := by
  simp only [thin,Expr.eval,smaller_eq,roundedUp_eq,mul_eq]
  rfl

theorem locate_eq (hx : x 0 = Q) (hy : x 1 = S) (hd : x 2 = D)
    (hf : f.eval x ≤ H+1) (hi : i.eval x ≤ H+1) (a : Term) :
    (locate H f i a).eval x =
      (number D (location Q S D (f.eval x) (i.eval x) (a.eval x))).val := by
  simp only [locate,add_eq,smaller_eq,sub_eq,mul_eq,origin_eq hx hy hf hi,side,depth,
    Expr.eval,hd]
  rfl

end CoulombDynamics.Partition.WidthCache.Generator
