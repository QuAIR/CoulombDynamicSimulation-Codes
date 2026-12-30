module

public import CoulombDynamics.Endpoints.Maker.Comparison
public import CoulombDynamics.Endpoints.Builder.Run
public import CoulombDynamics.Uniform.Stream.TaggedBuilt

/-!
# An integer loop counter for a long stage
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.FinalTime.Maker

open Model Execution CoulombDynamics.Frame CoulombDynamics.Uniform

open Builder Matrix Leaf

variable {n m g d k w a b r l : ℕ} {t ε G : ℝ}
    {S : (Config n m g → ℂ) → Prop} {F : ℝ → Op n m g} {v : Fraction}

def divisions (k : ℕ) (v : Fraction) : ℕ := (k*v.num.natAbs+v.den-1)/v.den+1

theorem divisions_eq (k : ℕ) (hv : v.Fits a) (he : v.value = t) (ht : 0 ≤ t) :
    divisions k v = subdivisions k t := by
  have hd := hv.1
  have h₁ : 0 ≤ (v.num:ℝ) := by
    rw [← he,Fraction.value,le_div_iff₀ (by positivity),zero_mul] at ht
    exact ht
  have h₂ : (v.num.natAbs:ℝ) / v.den = t := by
    rw [Nat.cast_natAbs,Int.cast_abs,abs_of_nonneg h₁]
    exact he
  exact (subdivisions_exact _ _ hd _).symm.trans (congrArg _ h₂)

def Loop (S : (Config n m g → ℂ) → Prop) (F : ℝ → Op n m g)
    (t : ℝ) (k bits : ℕ) (ε : ℝ) (w : ℕ) (G : ℝ) (d r : ℕ) : Type :=
  ∀ u δ : Fraction, Interval t u.value δ.value → δ.value ≤ 1/(k:ℝ) →
    u.Fits bits → δ.Fits bits →
    Execution.MarkedBuilt S (ordered (affine F u.value δ.value) 1) ε w G d n r

/-- The supplied program receives a pair of rational words, at the
requested index, without any precomputed table of times. -/
def Loop.run (hS : Sector S) (hF : Flow F) (ht : 0 ≤ t)
    (hk : 0 < k) (v : Fraction) (hv : v.Fits a) (he : v.value = t) (h₂ : k ≤ 2^b)
    (h : Loop S F t k (partBits a b) ε w G d r)
    (hn : 1 ≤ n) (hl : subdivisions k t*n ≤ l) :
    Execution.MarkedBuilt S (ordered F t) (subdivisions k t * ε) w (subdivisions k t * G)
      (subdivisions k t * d) l (2*r+1) := by
  let R := divisions k v
  have hr : R = subdivisions k t := divisions_eq k hv he ht
  have hm : R ≤ 2^(b+a+2) := hr.trans_le (subdivisions_binary ht (he ▸ hv.height) h₂)
  let δ := localGap v R
  have hd : δ.Fits (a+(b+a+2)) := hv.times (integer_fits _ hm).reciprocal
  have hd' : δ.value = spacing k t := by rw [localGap_value,he,hr,spacing]
  let u (i : ℕ) := (integer i).times δ
  have hu (i : ℕ) : (u i).value = i * spacing k t := by simp [u,hd']
  let U := fun i : ℕ => ordered F (i*spacing k t)
  let V := fun i : ℕ => ordered (affine F (i*spacing k t) (spacing k t)) 1
  have h₀ : U R = ordered F t := by simp only [U,hr,spacing_total]
  refine ((Execution.MarkedBuilt.iterate (R:=R) (G:=G) (ε:=ε) (d:=d) (r:=r) U V (by simp [U]) (fun _ _ => hF.unitary _)
    (fun i _ => hF.preserves hS (i*spacing k t)) ?_ hn
    (show R*n ≤ l by rwa [hr]) ?_).mapTarget h₀).mono
    (by rw [hr]) le_rfl (by rw [hr]) (by rw [hr]) le_rfl le_rfl
  · intro i _
    dsimp only [V,U]
    rw [affine_step hF.continuous hF.skew,Nat.cast_succ,add_mul,one_mul]
  · intro i hi
    have hi' : i < subdivisions k t := hi.trans_eq hr
    have h₁ : Interval t (u i).value δ.value := by
      rw [hu,hd']
      exact part_interval hk ht hi'
    have h₃ : δ.value ≤ 1/(k:ℝ) := hd'.trans_le (subdivisions_below hk t)
    exact (h _ _ h₁ h₃ ((integer_fits _ (hi.le.trans hm)).times hd)
      (hd.mono (Nat.le_add_left _ _))).mapTarget (by rw [hu,hd'])

end CoulombDynamics.FinalTime.Maker
