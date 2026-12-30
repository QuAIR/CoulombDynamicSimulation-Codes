module

public import CoulombDynamics.Endpoints.Generated
public import CoulombDynamics.Endpoints.PrintScan
public import CoulombDynamics.Endpoints.Scan

/-!
# Streaming the elementary scan with a scalar source description
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.FinalTime

open Model Execution CoulombDynamics.Frame CoulombDynamics.Uniform

open Overhead

def scanWork (C g : ℕ) (P : Overhead) : Overhead :=
  (2+3*const C+1)*P.subst (scanBits C g)

theorem PrintScan.steps {P : Overhead} {g : ℕ} (hP : PrintScan P) (hg : 1 ≤ g) (C : ℕ) :
    GeneratedLabelled g C .scan (scanFrequency C) (scanFactor C g P) (scanWork C g P) := by
  intro n m p T ε hi Q a ht r h z _ u δ hx hδ hu hd
  obtain ⟨hn,hm,hN⟩ := hi.indices r ht
  obtain ⟨h₁,h₂⟩ := r.records_bounds hi.electrons hi.admissible
  let H := scanBits C g Q
  have hh : H = clockBits (scanFrequency C) Q + Q + g := rfl
  have hQ : Q ≤ H := by omega
  have hr : 2^Q ≤ 2^H := Nat.pow_le_pow_right (by decide) hQ
  have hq : 32 ≤ frameOrder C (budgetLog n m T ε) := by unfold frameOrder; omega
  obtain ⟨word,hprint,⟨x⟩,hc,hgates⟩ := hP z r h hi.electrons hi.cutoff hg hq ht.order hm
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
  have hs : scanWork C g P Q = (2+3*C+1)*P H := by
    rw [scanWork,times_eval,subst_apply]
    rfl
  have hb : P H ≤ scanWork C g P Q := hs.symm ▸ Nat.le_mul_of_pos_left _ (by omega)
  have hp := (x.scale h₂).compile.mono le_rfl hs.ge hb
  have hlen : (Code.compile word).length ≤ n*scanFactor C g P Q := by
    rwa [Code.length_compile]
  simp only [Mode.storage,Mode.levels,reduceCtorEq,ite_false,one_mul]
  exact Scheduled.of_program (Code.compile word) ((hc.weaken he).restrict (fun _ _ => trivial))
    (by simpa using hw) (by exact_mod_cast hlen) ((RunsIn.sequential _).weaken hlen) (hprint.compile.mono hb) hp

end CoulombDynamics.FinalTime
