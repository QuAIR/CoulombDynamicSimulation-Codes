module

public import CoulombDynamics.Endpoints.Maker.Input
public import CoulombDynamics.Endpoints.Direct
public import CoulombDynamics.Leaf.LabelScan

/-!
# A direct-scan generator with one shared source column
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.FinalTime.Maker

open Model Execution CoulombDynamics.Frame CoulombDynamics.Uniform Builder Overhead

open Workspace.Borrow.Lookup.ReadCursor.Overlay

variable {n m g C a L Q : ℕ} {p : Parameters} {T ε : ℝ} {P : Overhead}

def scanCalls (hP : Leaf.BankScanFactory P) (hg : 1 ≤ g)
    (hi : Instance p n m C T ε) (hL : budgetLog n m T ε = L)
    (ht : Tuned C a L Q) (r : ScalarSample p T (roundingBits C L))
    (y : Bank p.sources) (hy : y = slots r Q) :
    Calls r (frameOrder C L) C Q (Labelled (n:=n) (m:=m) (g:=g)) .scan (scanFrequency C)
      (scanFactor C g P) (scanWork C g P) := by
  intro h z _ u δ hx hδ hu hd
  obtain ⟨hn,hm,hN⟩ := hi.indices r (Q:=Q) (a:=a) (by rwa [hL])
  obtain ⟨h₁,h₂⟩ := r.records_bounds hi.electrons hi.admissible
  let H := scanBits C g Q
  have hh : H = clockBits (scanFrequency C) Q + Q + g := rfl
  have hQ : Q ≤ H := by omega
  have hr : 2^Q ≤ 2^H := Nat.pow_le_pow_right (by decide) hQ
  have hq : 32 ≤ frameOrder C L := by unfold frameOrder; omega
  let out := hP.build (Q:=Q) z r h y hy hN hi.electrons hi.cutoff hg hq ht.order hm
    hQ (ht.bits.trans hQ) hQ (hn.trans hr)
    (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) (by omega : g ≤ H)))
    (by omega) u δ hx (hδ.trans (scan_step_le (by omega) h₂))
    (hu.mono (by omega)) (hd.mono (by omega))
  let word := out.toScanResult.code
  let x := out.toScanResult.walk
  have hw : P H ≤ scanFactor C g P Q := by
    simpa only [scanFactor,Overhead.subst_apply,H] using
      perElectron.ge C Q (P.subst (scanBits C g))
  have hl : word.length ≤ n * scanFactor C g P Q := by
    apply out.length.trans
    simpa only [scanFactor,Overhead.subst_apply,H] using
      perElectron.total (u:=P.subst (scanBits C g)) (Q:=Q) h₂
  have he : unitError Q ≤ segmentError (scanFactor C g P) Q (r.records n) :=
    segmentError.ge_dyadic (perElectron.pos _ _ _) (by omega)
  have hs : scanWork C g P Q = (2+3*C+1)*P H := by
    rw [scanWork,times_eval,subst_apply]
    rfl
  have hb : P H ≤ scanWork C g P Q := hs.symm ▸ Nat.le_mul_of_pos_left _ (by omega)
  let hp := (x.scale h₂).compile.mono le_rfl hs.ge hb
  have hlen : (Code.compile word).length ≤ n*scanFactor C g P Q := by
    rwa [Code.length_compile]
  simp only [Mode.storage,Mode.levels,reduceCtorEq,ite_false,one_mul]
  exact Execution.MarkedBuilt.of_program (Code.compile word) ((out.clean.weaken he).restrict (fun _ _ => trivial))
    (by simpa using hw) (by exact_mod_cast hlen) ((RunsIn.sequential _).weaken hlen)
    (out.printable.compile.mono hb) hp (out.annotated.compile.mono hb)

def scan (hP : Leaf.BankScanFactory P) (hg : 1 ≤ g)
    (hc : Enough a C (scanFrequency C) (scanFactor C g P)) :
    All g C .scan
      (price C a (scanFrequency C) (scanFactor C g P) (scanWork C g P)) := by
  intro n m p T ε hi s e k hk
  apply fromAnswers hi Sector.all s e hk hc
  intro L δ hδ hL
  let r := s.sample (roundingBits C L)
  let Q := resolution C a L
  let y := slots r Q
  exact scanCalls hP hg hδ hL (resolution_tuned C a L) r y rfl

end CoulombDynamics.FinalTime.Maker
