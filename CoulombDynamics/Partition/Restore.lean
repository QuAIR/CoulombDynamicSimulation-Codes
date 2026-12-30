module

public import CoulombDynamics.Partition.Schema

/-!
# Recovering a roster's action on the full electronic register

Only labels present in the current interval may change. The local
propagator therefore extends to the ambient space by an identity on
all other records, for any choice of fixed spectator configuration.
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.Window.System

open ColorWord Model Matrix Subsystem
open scoped Matrix.Norms.L2Operator Classical

variable {n m g N w Q P : ℕ} {σ V : Type} {ξ T : ℝ}
  (D : System n m g N w σ V) (p : Span V)

def label (i : I D.pack p.e) : Fin p.count := Classical.choose i.property

theorem label_spec (i : I D.pack p.e) :
    p.e (D.label p i) = D.pack (.inl i.val) := Classical.choose_spec i.property

theorem roster_smooth : Smooth (roster p.e p.den D.G) := by
  refine ⟨fun e => (D.smooth.continuous (mapEdge p.e e)).const_smul
    ((p.den : ℝ) ^ (e.val.card - 1)), ?_⟩
  intro e t
  simp [roster, D.smooth.skew]

theorem roster_supported (s : Edge (Fin p.count)) (t : ℝ) :
    Frame.Supported (fun i => D.pack (.inl i)) (mapEdge p.e s).val
      (roster p.e p.den D.G s t) := by
  rw [roster, ← Complex.coe_smul]
  exact (D.recorded _ _).smul _

theorem local_smooth : Smooth (D.localTable p) :=
  ⟨fun s => slice_continuous _ _ ((D.roster_smooth p).continuous s),
    fun s t => slice_skew _ _ ((D.roster_smooth p).skew s t)⟩

theorem local_recorded : Recorded (D.label p) (D.localTable p) := by
  intro s t
  apply slice_supported _ _ _ _ (D.roster_supported p s t)
  intro i h
  obtain ⟨j,hj,hji⟩ := Finset.mem_map.mp h
  exact p.e.injective (hji.trans (D.label_spec p i).symm) ▸ hj

theorem inflate_full (t : ℝ) :
    inflate (Subsystem.separate (D.active p) (Record m g)) (full (D.localTable p) t) =
      full (roster p.e p.den D.G) t := by
  rw [full, full, inflate_sum]
  refine Finset.sum_congr rfl fun s _ => inflate_slice _ _ (D.roster_supported p s t) ?_
  intro i hi
  obtain ⟨j,_,hj⟩ := Finset.mem_map.mp hi
  exact ⟨j,hj⟩

theorem inflate_target (T : ℝ) :
    inflate (Subsystem.separate (D.active p) (Record m g)) (D.target p T) =
      path (roster p.e p.den D.G) T := by
  have hc := D.local_smooth p
  rw [target, path, ← inflate_ordered _ hc.full_continuous hc.full_skew, path]
  simp only [D.inflate_full]

theorem target_unitary (T : ℝ) :
    D.target p T ∈ Matrix.unitaryGroup (D.Data p) ℂ := (D.local_smooth p).path_unitary T

variable {D p}

theorem Valid.local_bounded (h : D.Valid p Q P ξ T) :
    Bounded (p.slots N) P ξ T (D.localTable p) := by
  refine ⟨fun s => ((D.local_smooth p).continuous s).continuousOn, ?_, ?_⟩
  · intro s t ht
    exact (slice_norm _ _ _).trans (h.bounded.norm s t ht)
  · intro s t ht hn
    exact h.bounded.size _ t ht (fun h0 => hn (by simp [localTable, h0, slice]))

theorem Valid.slots_pos (h : D.Valid p Q P ξ T) : 0 < p.slots N := by
  have hd := h.den
  exact (Nat.le_div_iff_mul_le p.positive).mpr (by omega)

theorem Valid.slot_count (h : D.Valid p Q P ξ T) : p.den * p.count ≤ 2 * N :=
  (Nat.mul_le_mul_left _ h.fits).trans (Nat.mul_div_le _ _)

theorem Valid.group (h : D.Valid p Q P ξ T) (hQ : 4 ≤ Q) (hi : p.internal N Q) :
    (D.group p).Valid Q P ξ T := by
  have hr := ((D.group p).internal_iff Q).mp hi
  have hh : (1 : ℝ) ≤ maxColors Q := by
    have := maxColors_ge hQ
    exact_mod_cast (show 1 ≤ maxColors Q by omega)
  refine ⟨D.local_smooth p, (D.local_recorded p).separated, ?_,
    (le_mul_of_one_le_right (by positivity) hh).trans hr, ?_⟩
  · rw [← (D.group p).width_eq]
    exact h.local_bounded
  · change (Fintype.card (Fin p.count) : ℝ) ≤ _
    rw [Fintype.card_fin]
    exact h.load

end CoulombDynamics.Partition.Window.System
