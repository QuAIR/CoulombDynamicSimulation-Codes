module

public import CoulombDynamics.Partition.CatalogClock
public import CoulombDynamics.Leaf.PrintWindow

/-!
# Instantiation of the tree's local contract by the uniform leaf solver

The existential choice of the gate list precedes the catalog, the
packed record type, the index numbering and the interval request.
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.Window

open ColorWord Model Execution CoulombDynamics.Frame CoulombDynamics.Uniform
open scoped Matrix.Norms.L2Operator Classical
set_option synthInstance.maxSize 2048

variable {n m g q b Q G H w t : ℕ}
  {p : Parameters} {T : ℝ} {P : Overhead}

theorem catalog_solver (hp : Leaf.PrintWindow P)
    (z : FinalTime.Stage) (r : ScalarSample p T b) (h : 0 < r.beta)
    (hn : 1 ≤ n) (hm : 1 ≤ m) (hg : 1 ≤ g) (hq : 32 ≤ q)
    (hq' : q ≤ G) (hm' : m ≤ 2^G) (hl : leafWidth Q ≤ G)
    (hG : G ≤ H) (hw : w ≤ H) (ht : b+t+2 ≤ w)
    (hQ : 4 ≤ Q) (hQ' : Q ≤ H) (hn' : n ≤ 2^H) (hg' : g ≤ 2^H)
    (hr : r.records n ≤ 2^t)
    (u δ : ℝ) (hu : Leaf.Interval (z.span r h n m q) u δ)
    (hd : δ ≤ 1 / (2^24*((G:ℝ)+2)^6)) (hu' : Height H u) (hd' : Height H δ) :
    ∃ a : Code (LeafBus Q w m g ⊕ Fin (P H)),
      Code.Printable (P H) a ∧ a.length ≤ P H ∧
      ∀ {N : ℕ} {V : Type} [DecidableEq V]
        (C : Leaf.Catalog (Label n r.Replica) V) (idx : V ↪ Fin (2*N)) (blank : Record m g)
        {G₀ : Table V (Config n m g)} (hs : Smooth G₀)
        (hs' : Recorded (fun i => C.pack (.inl i)) G₀) {speed τ ξ : ℝ},
        N ≤ 4*r.records n → 2*N < 2^w →
        (∀ s t, G₀ s t = speed • Leaf.cluster C.pack s.val (z.table r h n m g q) (u + speed*t)) →
        speed * τ = δ →
        Ready (systemOf C idx (Leaf.Source.src r w) blank hs hs') Q (q+1) ξ τ
          (Real.exp (-(Q:ℝ)/4)) (Code.compile a) := by
  have hβ : 0 < maxColors Q := by have := maxColors_ge hQ; omega
  have hs : 0 < leafWidth Q := by unfold leafWidth; positivity
  obtain ⟨a,hsrc,ha,hoff,ha'⟩ := hp z r h hs hn hm hg hq hq' hm' hl hG hw ht hQ'
    hn' hg' hr u δ hu hd hu' hd'
  refine ⟨a,hsrc,ha,?_⟩
  intro N V inst C idx blank G₀ h₀ h₁ speed τ ξ hN hww he hδ
  have hdv : inst = (fun a b => Classical.propDecidable (a = b)) := Subsingleton.elim _ _
  subst inst
  refine ⟨?_,?_⟩
  · have hzero := hoff 0 (by simp)
    have hz : Sum.elim (0 : Bits (LeafBus Q w m g)) (0 : Bits (Fin (P H))) = 0 := by
      funext i
      cases i <;> rfl
    rw [hz] at hzero
    exact hzero
  intro d hv hsmall
  have ht₁ := (hv.fits.trans (d.slots_le N)).trans_lt hww
  have ht₂ := hv.den.trans_lt (show N < 2^w by omega)
  have ht₃ := hv.slot_count.trans (show 2*N ≤ 8*r.records n by omega)
  have huse := ha' C d.e (fun v => (idx v).val) hv.fits (d.small hsmall).le ht₁ ht₂ ht₃
    (fun _ => blank)
  have hempty := C.empty (z.dense r h g hn hm (by omega : 1 ≤ q))
  rw [target_affine C idx (Leaf.Source.src r w) blank h₀ h₁ d hempty he hδ]
  exact (huse.operator (unitError_pos Q).le).trans (unit_error_exp Q)

end CoulombDynamics.Partition.Window
