module

public import CoulombDynamics.Execution.BuiltLoop
public import CoulombDynamics.Endpoints.Generated
public import CoulombDynamics.Endpoints.TreeParameters
public import CoulombDynamics.Uniform.Fraction

/-!
# Subintervals as pairs of bounded integers
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.FinalTime

open Model Execution CoulombDynamics.Frame CoulombDynamics.Uniform

open Matrix Leaf

variable {g n m : ℕ} {ε : ℝ}

variable {R x d r : ℕ} {F : ℝ → Op n m g} {a u δ G : ℝ} {S : (Config n m g → ℂ) → Prop}

def simulate_parts_built (hF : Flow F) (hS : Sector S) (hR : 0 < R)
    (hp : ∀ i : ℕ, i < R → Execution.Built S
      (ordered (affine F (u+i*(δ/R)) (δ/R)) 1) ε x G d n r) :
    Execution.Built S (ordered (affine F u δ) 1) (R*ε) x (R*G) (R*d) n (R*r+1+r+1) := by
  let U (i : ℕ) := ordered (affine F u δ) ((i:ℝ)/R)
  let V (i : ℕ) := ordered (affine F (u+i*(δ/R)) (δ/R)) 1
  have h := hF.affine u δ
  have h₁ : U R = ordered (affine F u δ) 1 := by
    simp only [U, div_self (by exact_mod_cast hR.ne' : (R:ℝ) ≠ 0)]
  refine (Execution.Built.repeatShort U V (by simp [U]) (fun _ _ => h.unitary _)
    (fun _ _ => h.preserves hS _) ?_ hp).mapTarget h₁
  intro i _
  dsimp only [U,V]
  rw [affine_ordered hF.continuous hF.skew u δ]
  dsimp only
  rw [show u+δ*(i/R) = u+i*(δ/R) by ring, ← Matrix.mul_assoc,
    affine_step hF.continuous hF.skew,Nat.cast_succ]
  congr 2
  ring

def localGap (δ : Fraction) (R : ℕ) : Fraction :=
  δ.times (Fraction.literal R).reciprocal

def localStart (u δ : Fraction) (R i : ℕ) : Fraction :=
  u.plus ((Fraction.literal i).times (localGap δ R))

variable {Q i : ℕ}

@[simp] theorem localGap_value (v : Fraction) (R : ℕ) :
    (localGap v R).value = v.value / R := by
  simp [localGap,div_eq_mul_inv]

theorem localStart_value {w v : Fraction} {A B : ℕ} (hu : w.Fits A) (hd : v.Fits B)
    (R i : ℕ) : (localStart w v R i).value = w.value + i*(v.value / R) := by
  have h : 0 < ((Fraction.literal i).times (localGap v R)).den := by
    have h₀ := Fraction.fits_literal (b:=R) R (by simpa using Nat.lt_two_pow_self (n:=R) |>.le)
    simpa only [localGap,Fraction.times,Fraction.literal,one_mul] using (hd.times h₀.reciprocal).1
  simp [localStart,Fraction.plus_value hu.1 h]

theorem tree_fractions (g : ℕ) {u δ : Fraction}
    (hu : u.Fits (clockBits treeFrequency Q))
    (hd : δ.Fits (clockBits treeFrequency Q)) (hr : R ≤ 2^Q) (hi : i ≤ R) :
    (localStart u δ R i).Fits (treeBits g Q) ∧ (localGap δ R).Fits (treeBits g Q) := by
  have h₀ := Fraction.fits_literal (b:=Q) R (by simpa using hr)
  have h₁ := Fraction.fits_literal (b:=Q) i (by simpa using hi.trans hr)
  have h₂ := hd.times h₀.reciprocal
  have hw := (treeBits_big g Q).2.2.2.2
  exact ⟨(hu.plus (h₁.times h₂)).mono (by omega),h₂.mono (by omega)⟩

end CoulombDynamics.FinalTime
