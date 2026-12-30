module

public import CoulombDynamics.Leaf.PrintGuard
public import CoulombDynamics.Leaf.Factory

/-!
# Uniform simulation inside a single window

For each stage and pair of physical times one controlled circuit works
at every supported roster and catalog. All stored source parameters,
address words, temporary gates and failed branches are accounted for.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator

open CoulombDynamics.Model CoulombDynamics.Frame
open scoped Classical


open CoulombDynamics.Execution CoulombDynamics.Workspace CoulombDynamics.Leaf.Formula
open CoulombDynamics.Partition CoulombDynamics.Leaf.Rates
set_option synthInstance.maxSize 2048

open BoundedBy

open WindowSpec Precision

set_option maxHeartbeats 1200000 in
def makeWindowFactory (P : Overhead) (hP : ∀ x : Load, x.allowance ≤ P x.H) :
    WindowFactory P := by
  refine ⟨?_⟩
  intro n m g q b Q G H w R t p T z r h hw hn hm _hg hq hG hmG hwG hGH hRH ht hQ
    hn' hg' hr u δ hi hδ hu hd
  have hm' : m ≤ 2^H := hmG.trans (Nat.pow_le_pow_right (by decide) hGH)
  have hr' : r.records n ≤ 2^H := hr.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hw' : w ≤ 2^H := (hwG.trans hGH).trans Nat.lt_two_pow_self.le
  have hh : H ≤ internal Q q H := by unfold internal; omega
  have hshape := shape (Q:=Q) hm' hr' (by omega : 1 ≤ q) (hG.trans hGH) (by omega) hw'
  obtain ⟨A,hA,hworks⟩ := Branch.WindowData.engine z h g hshape hw hr ht
    ((RationalWord.load u hu).mono hh) ((RationalWord.load δ hd).mono hh)
  obtain ⟨hc,hprint⟩ := billed (b:=b) hP hn' hm' hg' (hG.trans hGH) (hwG.trans hGH) hRH (by omega) hQ A
    (hA (direction z n m g q w (clock Q H) (ticket Q q) R))
  obtain ⟨t',hl⟩ := cap_bound (head m g R hw) _ hc
  let U := recovered A Q le_rfl
  let a := Guard.dispatch (head m g R hw) U t'
  have hoff := Guard.dispatch_off (head m g R hw) U t'
  have hp := Guard.dispatch_printable (head m g R hw) (WindowSpec.printable A le_rfl) t'
  refine ⟨a,hp.mono hprint,hl,hoff,?_⟩
  intro V _ W den slots C e index hslots hcap hW hden hmax x
  by_cases hp : 0 < slots
  · have ha := short_window z (by exact_mod_cast hmG : (m:ℝ) ≤ 2^G) (by omega : 1 ≤ q) hG hwG hδ
    have hL := speed_le z (by exact_mod_cast hn' : (n:ℝ) ≤ 2^H)
      (by exact_mod_cast hm' : (m:ℝ) ≤ 2^H) (by omega : 1 ≤ q) (hG.trans hGH)
      (by exact_mod_cast hw' : (w:ℝ) ≤ 2^H) (by omega : b ≤ H)
    refine Guard.dispatch_clean (e:=code C e index hslots hcap den R m g)
      (head m g R hw) U t' ?_ ?_
    · intro y
      rw [WindowSpec.first, ite_eq_left hp]
    · exact recover C e index hslots hcap hp hW hden hn hm hq hmax hi ha x A hworks hL
        le_rfl le_rfl
  · exact WindowSpec.empty C e index hslots hcap hw hn hm hq x (by omega) a hoff

def windowBudget : Overhead := Load.allowance_bound.val

def windowFactory : WindowFactory windowBudget :=
  makeWindowFactory windowBudget Load.allowance_bound.property

theorem print_window : ∃ P, PrintWindow P := ⟨windowBudget,windowFactory.printWindow⟩

theorem window_leaf : ∃ P, WindowSpec P := by
  obtain ⟨P,hP⟩ := print_window
  exact ⟨P,hP.windowSpec⟩

end CoulombDynamics.Leaf
