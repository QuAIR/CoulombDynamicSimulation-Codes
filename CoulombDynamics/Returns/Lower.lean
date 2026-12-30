module

public import CoulombDynamics.Returns.Charging

/-!
# Circuit consequences of the physical interval estimate

The separation of concerns here is internal. The public lower endpoints
specialize these inequalities to the Coulomb wave packets.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Returns

open Execution Model

def Signals (P : Parameters) (n m g : ℕ) (a C L : ℝ) : Prop :=
  ∀ (b : Picture) (t h : ℝ), 0 < h → h ≤ L →
    Witness n m g (step b P t h) (signal n (P.cutoff m) h) a C

variable {n m g K : ℕ} {P : Parameters} {a C L ε h : ℝ}
  {D W : Type} [Fintype D] [DecidableEq D] [Fintype W] [DecidableEq W]
  {e : Record m g ↪ Bits D} {b : Picture} {l : Timeline (Wires n D W)}

theorem Signals.floor (hw : Signals P n m g a C L)
    (hn : 2 ≤ n) (hm : 1 ≤ m) (ha : 0 < a) (he : 0 ≤ ε) (het : ε ≤ tolerance a C)
    (e : Record m g ↪ Bits D) (b : Picture) :
    Floor (W:=Wires n D W) (fun t p => AtCut e p (target b P t) ε) n
      (detection n (P.cutoff m)) L := by
  intro t h p q hd hL hs ht
  have hh := (detection_pos (n:=n) (by omega) _).trans_le hd
  have hS := (signal_iff (by omega : 1 ≤ n) (P.cutoff_pos hm) hh.le).mpr hd
  exact interval_gate_floor b P t h hn hS ha he het (hw b t h hh hL) hs ht

theorem Signals.uniform (hw : Signals P n m g a C L)
    (hn : 2 ≤ n) (hm : 1 ≤ m) (ha : 0 < a) (he : 0 ≤ ε) (het : ε ≤ tolerance a C)
    (hl : ReturnsAt e b P ε l) (hg : l.gaps = List.replicate K h)
    (hd : detection n (P.cutoff m) ≤ h) (hL : h ≤ L) :
    (∀ z ∈ l, n ≤ 4*z.gates.length) ∧ n*K ≤ 4*l.word.length :=
  (hw.floor hn hm ha he het e b).uniform hl hg hd hL

theorem Signals.irregular (hw : Signals P n m g a C L)
    (hn : 2 ≤ n) (hm : 1 ≤ m) (ha : 0 < a) (he : 0 ≤ ε) (het : ε ≤ tolerance a C)
    (hl : ReturnsAt e b P ε l) (hd : detection n (P.cutoff m) ≤ L/2)
    (hg : ∀ x ∈ l.gaps, 0 < x ∧ x ≤ L/2) :
    n * (effective (detection n (P.cutoff m)) l.gaps - 1) / 8 ≤ (l.word.length:ℝ) :=
  (hw.floor hn hm ha he het e b).irregular (detection_pos (by omega) _) hd hl hg

theorem detection_fits {c : ℝ} (P : Parameters) (hc : 0 < c)
    (hn : packingSize g ⌈1/(c/2)⌉₊ ≤ n) (hpack : 2*n ≤ g*modes m) :
    detection n (P.cutoff m) ≤ c * P.side / n / 2 := by
  have hc' : 0 < c/2 := by positivity
  obtain ⟨x,_,hx,hd,_⟩ := matching_nonempty P hc' hn hpack
  exact hd.trans (hx.trans (le_of_eq (by ring)))

/-- Minimum size among allowed programs. The witness of finiteness is
supplied by the verified upper construction before taking a minimum. -/
def costs (P : Parameters) (n m g : ℕ) (D : Type) [Fintype D] [DecidableEq D]
    (e : Record m g ↪ Bits D) (b : Picture) (ε : ℝ) (gaps : List ℝ) : Set ℕ :=
  {k | ∃ (w : ℕ) (l : Timeline (Wires n D (Fin w))), l.gaps = gaps ∧
    ReturnsAt e b P ε l ∧ l.word.length = k}

theorem minimum_attained {s : Set ℕ} (hs : s.Nonempty) : sInf s ∈ s ∧ ∀ k ∈ s, sInf s ≤ k :=
  ⟨Nat.sInf_mem hs, fun _ hk => Nat.sInf_le hk⟩

theorem Signals.uniform_minimum (hw : Signals P n m g a C L)
    (hn : 2 ≤ n) (hm : 1 ≤ m) (ha : 0 < a) (he : 0 ≤ ε) (het : ε ≤ tolerance a C)
    (hd : detection n (P.cutoff m) ≤ h) (hL : h ≤ L)
    {k : ℕ} (hk : k ∈ costs P n m g D e b ε (List.replicate K h)) :
    n*K ≤ 4 * sInf (costs P n m g D e b ε (List.replicate K h)) ∧
      sInf (costs P n m g D e b ε (List.replicate K h)) ≤ k := by
  obtain ⟨⟨w,l,hg,hl,hcost⟩,hmn⟩ := minimum_attained (Set.nonempty_of_mem hk)
  refine ⟨?_, hmn _ hk⟩
  rw [← hcost]
  exact (hw.uniform hn hm ha he het hl hg hd hL).2

end CoulombDynamics.Returns
