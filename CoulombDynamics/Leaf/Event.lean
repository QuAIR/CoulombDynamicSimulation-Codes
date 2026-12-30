module

public import CoulombDynamics.Leaf.ImpactTrace

/-!
# A complete arithmetic trace for any physical edge

The coefficient, relative coordinate, momentum update and
normalization are tied to the actual rounded generator table. Repeated
or noncanonical electronic edges are discarded.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Frame CoulombDynamics.Model

variable {n m g s : ℕ} {σ : Type*}

def event (s : ℕ) (p : Parameters) (S : Charges σ) (κ w : ℝ) (filtering : Bool)
    (e : Edge n σ) (x : Config n m g) (t : TransferCoins m) :
    Answer (Config n m g) (TransferCoins m) :=
  let B := (p.side*w)^2
  match e with
  | (.inl i,.inl j) =>
    if i < j then
      ((Geometry.electron x i j).impact κ w B filtering (Polar.flux s p.side⁻¹ 1 0) t).answer
        (electronKick i j) x t
    else ⟨x,t,Polar.scalar 0⟩
  | (.inl i,.inr a) =>
    ((Geometry.source x i).impact κ w B filtering
      (Polar.flux s p.side⁻¹ (-S.value a) (S.position a)) t).answer (sourceKick i) x t
  | _ => ⟨x,t,Polar.scalar 0⟩

variable (p : Parameters) (S : Charges σ) {κ w : ℝ} (hκ : 4 ≤ κ * p.side^2)
  (hm : 1 ≤ m) (hs : 8 ≤ s)

include hs

theorem event_window (hw : 1 ≤ w) (e : Edge n σ) (x : Config n m g) (t : TransferCoins m) :
    (event s p S κ w true e x t).Describes (windowCollision p S hκ hm hw e) s 1 x t := by
  rcases e with ⟨i|a,j|b⟩
  · by_cases h : i < j <;> simp only [windowCollision,event,h,dite_true,dite_false,ite_true,
      ite_false,id,Answer.Describes]
    · apply Scaled.Trace.mpr
      · apply Scaled.Trace.mpr
        · exact Geometry.impact_trace hs
            ((electronKick i j).solve_filtered p _ (weight_amplitude p) κ w hm hw
              (pairRelative i j) _ (Polar.electron_flux s p) (electron_cover p hκ h.ne) x t)
            rfl (fun _ _ => Geometry.test_pair κ w _ h.ne)
            (fun _ _ h' => pair_relative_out h.ne h')
        · rw [pair_eq_edge]
      · simp [collision,h]
    · apply Scaled.Trace.mpr
      · apply Scaled.Trace.mpr
        · apply Scaled.Trace.zero
        · rw [low_zero]
      · simp [collision,h]
  · exact Geometry.impact_trace hs
      ((sourceKick i).solve_filtered p _ (sourceAmp_bound p (S.nonneg b) (S.le_one b) _) κ w hm hw
        (sourceRelative i) _ (Polar.source_flux s p _ _) (source_cover p hκ i) x t)
      rfl (fun _ _ => Geometry.test_source κ w _) (fun _ _ h' => source_relative_out h')
  all_goals
    simp only [windowCollision,event,id,Answer.Describes]
    apply Scaled.Trace.mpr
    · apply Scaled.Trace.zero
    · simp [collision,low_zero]

theorem event_bare (e : Edge n σ) (x : Config n m g) (t : TransferCoins m) :
    (event s p S 0 0 false e x t).Describes (bareCollision p S hm e) s 1 x t := by
  rcases e with ⟨i|a,j|b⟩
  · by_cases h : i < j <;> simp only [bareCollision,event,h,dite_true,dite_false,ite_true,
      ite_false,id,Answer.Describes,mul_zero,zero_pow (by decide : 2 ≠ 0)]
    · apply Scaled.Trace.mpr
      · apply Scaled.Trace.mpr
        · exact Geometry.impact_trace hs
            ((electronKick i j).solve_bare p _ (weight_amplitude p) hm
              (pairRelative i j) _ (Polar.electron_flux s p) x t)
            rfl (fun _ _ => Geometry.test_pair 0 0 _ h.ne)
            (fun _ _ h' => pair_relative_out h.ne h')
        · rw [pair_eq_edge]
      · simp [collision,h]
    · apply Scaled.Trace.mpr
      · apply Scaled.Trace.zero
      · simp [collision,h]
  · simp only [event,mul_zero,zero_pow (by decide : 2 ≠ 0)]
    exact Geometry.impact_trace hs
      ((sourceKick i).solve_bare p _ (sourceAmp_bound p (S.nonneg b) (S.le_one b) _) hm
        (sourceRelative i) _ (Polar.source_flux s p _ _) x t)
      rfl (fun _ _ => Geometry.test_source 0 0 _) (fun _ _ h' => source_relative_out h')
  · exact Scaled.Trace.zero _ _ _
  · exact Scaled.Trace.zero _ _ _

end CoulombDynamics.Leaf
