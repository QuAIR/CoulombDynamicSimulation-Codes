module

public import CoulombDynamics.Uniform.Startup.Cuts

/-!
# Sizing the startup arithmetic from the visible input
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Uniform.Startup

open Execution Model Machine CoulombDynamics.Frame

open FinalTime Returns

variable {n m C b w : ℕ} {p : Parameters} {T ε : ℝ}

/-- Width of a nonnegative magnitude in the inclusive convention
`x ≤ 2^a`. One more bit suffices for the ordinary binary representation. -/
def extent (n m b : ℕ) (t z : ℤ) :=
  max (max (Nat.clog 2 n) (Nat.clog 2 m))
    (max b (max (Nat.clog 2 t.natAbs) (Nat.clog 2 z.natAbs)))

theorem input_length (hi : Instance p n m C T ε) (a : Supply p T)
    (s : ∀ i, DyadicSample i ε) (hs : Stop (fun k => (s k).code) b) :
    extent n m b (a.time 0).code (s b).code ≤ budgetLog n m T ε + 4 := by
  obtain ⟨hb,hz⟩ := read_bound s hi.electrons hi.cutoff hi.time hi.accuracy hi.le_one hs
  obtain ⟨hn,hm,hT,_⟩ := hi.scale
  have ht := a.time_code hi.time (show T ≤ 2^budgetLog n m T ε by linarith) 0
  have en := Nat.clog_le_of_le_pow (show n ≤ 2^budgetLog n m T ε by exact_mod_cast hn)
  have em := Nat.clog_le_of_le_pow (show m ≤ 2^budgetLog n m T ε by exact_mod_cast hm)
  have et := Nat.clog_le_of_le_pow ht
  have ez := Nat.clog_le_of_le_pow (hz b le_rfl)
  unfold extent
  omega

theorem ratio_length (n m b : ℕ) (t z : ℤ) :
    let w := extent n m b t z
    Nat.clog 2 (Ratio.ratio n m b t z) ≤ Machine.width Ratio.program w := by
  intro w
  have len {x : ℕ} (h : Nat.clog 2 x ≤ w) : x ≤ 2^w :=
    (Nat.le_pow_clog (by decide : 1 < 2) x).trans (Nat.pow_le_pow_right (by decide) h)
  have hn := len (x:=n) (by unfold w extent; omega)
  have hm := len (x:=m) (by unfold w extent; omega)
  have ht := len (x:=t.natAbs) (by unfold w extent; omega)
  have hz := len (x:=z.natAbs) (by unfold w extent; omega)
  have hb : (2:ℕ)^b ≤ 2^w := Nat.pow_le_pow_right (by decide) (by unfold w extent; omega)
  have h : ∀ j, Ratio.seed n m (2^b) t z j ≤ 2^w := by
    intro j
    cases j <;> simp only [Ratio.seed] <;> omega
  rw [← Ratio.computed]
  apply Nat.clog_le_of_le_pow
  exact ((Ratio.program .answer).eval_lt h).le.trans
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _
      ((le_size Ratio.program .answer).trans (Nat.le_succ _))))

def bank (n m b K : ℕ) (t z : ℤ) :=
  Machine.width Ratio.program (extent n m b t z) + Nat.clog 2 K + 10

def ceiling (L : ℕ) := Machine.width Ratio.program (L+4) + L + 10

theorem bank_size (hi : Instance p n m C T ε) (a : Supply p T)
    (s : ∀ i, DyadicSample i ε) (hs : Stop (fun k => (s k).code) b) (K : ℕ) :
    let w := bank n m b K (a.time 0).code (s b).code
    outputLog n m T ε K + 4 ≤ w ∧ w ≤ ceiling (outputLog n m T ε K) := by
  intro w
  have h := ratio_length n m b (a.time 0).code (s b).code
  have hj := (readIndex_spec n m hi.time hi.accuracy a s hs).1
  change budgetLog n m T ε ≤ max 4 (Nat.clog 2 (Ratio.ratio n m b (a.time 0).code
    (s b).code)) at hj
  unfold w bank outputLog
  constructor
  · omega
  have hi' := input_length hi a s hs
  unfold ceiling Machine.width
  exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ (by omega))
    (by omega)) le_rfl

end CoulombDynamics.Uniform.Startup
