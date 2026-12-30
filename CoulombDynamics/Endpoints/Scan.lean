module

public import CoulombDynamics.Endpoints.Dimensions

/-!
# Direct scanning on all labelled records
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.FinalTime

open Model Execution CoulombDynamics.Frame CoulombDynamics.Uniform

open Overhead

def scanFrequency (C : ℕ) : Overhead := (2+3*const C)*2^24*(input+2)^5

def scanBits (C g : ℕ) : Overhead := clockBits (scanFrequency C) + input + const g

def scanFactor (C g : ℕ) (P : Overhead) : Overhead :=
  perElectron C (P.subst (scanBits C g))

variable {n m g C Q N : ℕ} {P : Overhead}

theorem scan_step_le (hN : 1 ≤ N) (hN' : N ≤ (2+3*C)*n) :
    1/(Mode.scan.frequency (scanFrequency C) Q n : ℝ) ≤
    1/((N:ℝ)*2^24*((Q:ℝ)+2)^5) := by
  apply one_div_le_one_div_of_le (by positivity)
  change _ ≤ (((((2+3*C)*2^24*(Q+2)^5+1)*n:ℕ)):ℝ)
  have he : N*2^24*(Q+2)^5 ≤ ((2+3*C)*2^24*(Q+2)^5+1)*n := by
    apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hN')).trans
    conv_rhs => rw [Nat.add_mul]
    apply le_trans _ (Nat.le_add_right _ _)
    exact le_of_eq (by ac_rfl)
  exact_mod_cast he

theorem ScanLeaf.steps (hP : ScanLeaf P) (hg : 1 ≤ g) (C : ℕ) :
    LabelledSteps g C .scan (scanFrequency C) (scanFactor C g P) := by
  intro n m p T ε hi Q a ht r h z _ u δ hx hδ hu hd
  obtain ⟨hn,hm,hN⟩ := hi.indices r ht
  obtain ⟨h₁,h₂⟩ := r.records_bounds hi.electrons hi.admissible
  let H := scanBits C g Q
  have hh : H = clockBits (scanFrequency C) Q + Q + g := rfl
  have hQ : Q ≤ H := by omega
  have hr : 2^Q ≤ 2^H := Nat.pow_le_pow_right (by decide) hQ
  have hq : 32 ≤ frameOrder C (budgetLog n m T ε) := by unfold frameOrder; omega
  obtain ⟨word,hc,hgates⟩ := hP z r h hi.electrons hi.cutoff hg hq ht.order hm
    hQ (ht.bits.trans hQ) hQ (hn.trans hr)
    (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) (by omega : g ≤ H)))
    (by omega) u δ hx (hδ.trans (scan_step_le (by omega) h₂))
    (hu.mono (by omega)) (hd.mono (by omega))
  have hw : P H ≤ scanFactor C g P Q := by
    simpa only [scanFactor,Overhead.subst_apply,H] using
      perElectron.ge C Q (P.subst (scanBits C g))
  have hl : word.length ≤ n * scanFactor C g P Q := by
    apply hgates.trans
    simpa only [scanFactor,Overhead.subst_apply,H] using
      perElectron.total (u:=P.subst (scanBits C g)) (Q:=Q) h₂
  have he : unitError Q ≤ segmentError (scanFactor C g P) Q (r.records n) :=
    segmentError.ge_dyadic (perElectron.pos _ _ _) (by omega)
  simpa only [Mode.storage,Mode.levels,reduceCtorEq,ite_false,one_mul] using
    serial_step (S:=Labelled) word (hc.weaken he) hw hl

theorem ScanLeaf.compile (hP : ScanLeaf P) (hg : 1 ≤ g) (C : ℕ) :
    ∃ t : Overhead, AllInputs .scan g C t :=
  (hP.steps hg C).compile

end CoulombDynamics.FinalTime
