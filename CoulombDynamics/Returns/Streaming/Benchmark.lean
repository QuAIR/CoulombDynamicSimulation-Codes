module

public import CoulombDynamics.Returns.Streaming.Example
public import CoulombDynamics.Returns.Streaming.Finite

/-!
# The clustered construction with finite gates and distinct physical cuts
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Returns.Example

open Execution Model Streaming FinalTime.Builder

variable {s n₀ C g : ℕ} {P : Parameters} {ε : ℝ} {r : Overhead}

open FinalTime (operationError operationBits)

theorem nonempty_edits {W : Type} [Fintype W] [DecidableEq W] {l k : Timeline W} {δ : ℝ}
    (h : Edits δ l k) (h₁ : ∀ z ∈ l, 1 ≤ z.gates.length) : ∀ z ∈ k, 1 ≤ z.gates.length := by
  induction h with
  | nil => simp
  | cons _ hp _ ih =>
    intro z hz
    rcases List.mem_cons.mp hz with rfl|hz
    · rw [hp.length]
      exact h₁ _ List.mem_cons_self
    exact ih (fun y hy => h₁ _ (List.mem_cons_of_mem _ hy)) _ hz

def Separated (P : Parameters) (s g : ℕ) (b : Picture) (ε : ℝ) (r : Overhead) : Prop :=
  let j := clusterLog s ε
  let a := operationBits (periodBudget r) j + 1
  let G := returnBound (periodBudget r j) (s^6) (s^11) (s^12) P 1
  G ≤ 2*(periodBudget r j:ℝ)*(s:ℝ)^18 ∧
  ∃ l : Run (s^6) (s^11) g (r j+1),
    RunSpec P b ε (blocks s) G l ∧
    Traffic P (s^12) 1 (periodBudget r) (periodCharge r) j l ∧
    ∃ k : Run (s^6) (s^11) g (r j+1),
      Rendering P (s^12) 1 (periodBudget r) (periodCharge r) j a (charge r j) l k ∧
      Encoded a (charge r j) k ∧ Edits (Frame.unitError a) l k ∧
      (∀ z ∈ k, 1 ≤ z.gates.length) ∧ RunSpec P b ε (blocks s) G k ∧
      ∀ u, Edits (Frame.unitError a) k u →
        (∀ z ∈ u, 1 ≤ z.gates.length) ∧ RunSpec P b ε (blocks s) G u

theorem separated (hsolve : FermionFamily g C r)
    (hs : 2 ≤ s) (hp : P.side = (s:ℝ)^2)
    (ha : P.Admissible (s^6) C) (he : 0 < ε) (he' : ε < 1/2)
    (hclose : constant C/(s:ℝ)^6 ≤ ε/4) (b : Picture) : Separated P s g b ε r := by
  have hn : 1 ≤ s^6 := Nat.succ_le_of_lt (by positivity)
  have hm : 1 ≤ s^11 := Nat.succ_le_of_lt (by positivity)
  have hk : 1 ≤ s^12 := Nat.succ_le_of_lt (by positivity)
  let L := clusterLog s ε
  have hi : FinalTime.Instance P (s^6) (s^11) C 1 ε := ⟨ha,hn,hm,by norm_num,he,he'⟩
  have hL : budgetLog (s^6) (s^11) 1 ε ≤ L :=
    (log_mono _ _ zero_le_one le_rfl (by positivity : 0 < ε/2) (by linarith : ε/2 ≤ ε)).trans
      (by unfold L clusterLog outputLog; omega)
  have hK : s^12 ≤ 2^L := (Nat.le_pow_clog (b:=2) (by decide) _).trans
    (Nat.pow_le_pow_right (by decide) (by unfold L clusterLog outputLog; omega))
  obtain ⟨l,⟨hl,hg,hc,_⟩,hsrc,hemit⟩ := active_runs hsolve hs hp ha he he' hclose b
  have h₀ : CleanReturns (recordCode (s^11) g) b P ε l :=
    Timeline.Along.imp hc (fun _ _ h => h.weaken (by linarith))
  have hr : Reserved P b ε (operationError (periodBudget r) L) (charge r L) l := by
    refine ⟨fun z hz => (hsrc z hz).2,by unfold operationError; positivity,_,hc,?_⟩
    have hx := FinalTime.cumulative_error hi hL (hg.trans (size_bounds hi hL hK (periodBudget r)).2)
    change _ + _ * operationError _ L ≤ _
    linarith
  have hs₀ : RunSpec P b ε (blocks s)
      (returnBound (periodBudget r L) (s^6) (s^11) (s^12) P 1) l :=
    ⟨hl,hg,h₀,h₀.reduced,h₀.certified⟩
  obtain ⟨k,hstream,hen,hed,hs',hall⟩ := hr.render (a:=operationBits (periodBudget r) L) hs₀
    (hemit.traffic hi hL hk hK)
  have hpos := nonempty_edits hed (fun z hz => (hsrc z hz).1)
  refine ⟨?_,l,hs₀,hemit.traffic hi hL hk hK,k,hstream,hen,hed,hpos,hs',
    fun u hu => ⟨nonempty_edits hu hpos,hall u hu⟩⟩
  have hx := tight_bound P (periodBudget r L) (s^12) hn hm (algo hs hp).symm.le
  rw [period_time hs,Nat.cast_pow,Nat.cast_pow] at hx
  exact hx.trans_eq (by unfold L; ring)

end CoulombDynamics.Returns.Example
