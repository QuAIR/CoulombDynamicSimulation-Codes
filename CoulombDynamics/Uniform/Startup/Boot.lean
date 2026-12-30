module

public import CoulombDynamics.Uniform.Startup.Ratio
public import CoulombDynamics.Uniform.Startup.Scan
public import CoulombDynamics.Endpoints.Instance

/-!
# Precision selection by the terminating startup programs
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Uniform.Startup

open Execution Model Machine CoulombDynamics.Frame

open FinalTime

variable {n m C b w : ℕ} {p : Parameters} {T ε : ℝ}

def rate := factor Scan.program + factor Ratio.program + factor Doubling.stepper

/-- The two doubling loops separately construct the binary scale and
invert a bit length. The total allows a second call on the output count. -/
def work (b d k : ℕ) :=
  instructions Scan.program (b+1) + instructions Ratio.program 1 +
    instructions Doubling.stepper (b+d+k)

def bits (w : ℕ) :=
  storage Scan.program w + storage Ratio.program w + storage Doubling.stepper w

theorem cost_bound {d k : ℕ} (hb : b ≤ w) (hd : d ≤ w) (hk : k ≤ w) :
    work b d k ≤ rate * (3*(w+1)) ∧ bits w ≤ rate * (w+1) := by
  obtain ⟨a,x⟩ := costs Scan.program (b+1) w
  obtain ⟨c,y⟩ := costs Ratio.program 1 w
  obtain ⟨e,z⟩ := costs Doubling.stepper (b+d+k) w
  unfold work bits rate
  simp only [Nat.add_mul]
  constructor
  · exact Nat.add_le_add (Nat.add_le_add
      (a.trans (Nat.mul_le_mul_left _ (by omega)))
      (c.trans (Nat.mul_le_mul_left _ (by omega))))
      (e.trans (Nat.mul_le_mul_left _ (by omega)))
  exact Nat.add_le_add (Nat.add_le_add x y) z

def readRatio (n m w : ℕ) (a : Supply p T) (s : ∀ i, DyadicSample i ε) (b : ℕ) :=
  Ratio.eval n m b w (a.time 0).code (s b).code

theorem reached (hi : Instance p n m C T ε) (a : Supply p T)
    (s : ∀ i, DyadicSample i ε) (hs : Stop (fun k => (s k).code) b)
    (hw : budgetLog n m T ε + 4 ≤ w) :
    b ≤ w ∧ Scan.Into w (fun k => (s k).code) b ∧
    readRatio n m w a s b = Ratio.ratio n m b (a.time 0).code (s b).code := by
  obtain ⟨hb,hz⟩ := read_bound s hi.electrons hi.cutoff hi.time hi.accuracy hi.le_one hs
  have h₁ : b ≤ w := by omega
  have hf : ∀ i ≤ b, (s i).code.natAbs ≤ 2^w :=
    fun i h => (hz i h).trans (Nat.pow_le_pow_right (by decide) hw)
  have hl : 2^budgetLog n m T ε ≤ (2:ℕ)^w :=
    Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨hn,hm,hT,_⟩ := hi.scale
  have ht := a.time_code hi.time (show T ≤ 2^budgetLog n m T ε by linarith) 0
  exact ⟨h₁, Scan.at_stop hs hf, Ratio.outputs
    ((show n ≤ 2^budgetLog n m T ε by exact_mod_cast hn).trans hl)
    ((show m ≤ 2^budgetLog n m T ε by exact_mod_cast hm).trans hl) h₁
    (ht.trans (Nat.pow_le_pow_right (by decide) (by omega))) (hf b le_rfl)⟩

/-- Uniform in the transcript and bank width. The stopping flags use
only the registers and the next signed answer. The logarithm bound on
the width belongs to the proof of correctness of bounded arithmetic. -/
theorem configure (hi : Instance p n m C T ε) (a : Supply p T)
    (s : ∀ i, DyadicSample i ε) (hs : Stop (fun k => (s k).code) b)
    (hw : budgetLog n m T ε + 4 ≤ w) :
    let R := readRatio n m w a s b
    b ≤ w ∧ Scan.Into w (fun k => (s k).code) b ∧
      ∃ d ≤ w, Doubling.Ends R w d ∧
        max 4 (Doubling.run R w d .index) = readIndex n m a s b ∧
        work b d 0 ≤ rate * (3*(w+1)) ∧ bits w ≤ rate * (w+1) := by
  intro R
  obtain ⟨hb,hf,hr⟩ := reached hi a s hs hw
  have h : max 4 (Nat.clog 2 R) = readIndex n m a s b := by
    rw [show R = _ from hr]
    rfl
  have hlog := (readIndex_spec n m hi.time hi.accuracy a s hs).2
  have hd : Nat.clog 2 R ≤ w := by omega
  have hR := (Nat.le_pow_clog (by decide : 1 < 2) R).trans
    (Nat.pow_le_pow_right (by decide) hd)
  obtain ⟨d,hd',he,hv⟩ := Doubling.first hR
  exact ⟨hb,hf,d,hd',he,by rw [hv,h],cost_bound hb hd' (Nat.zero_le _)⟩

end CoulombDynamics.Uniform.Startup
