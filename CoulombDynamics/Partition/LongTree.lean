module

public import CoulombDynamics.Partition.LongRun
public import CoulombDynamics.Execution.Recode

/-!
# The partition tree over an arbitrary duration

There are N labels and 2N slots. The generator below is skew-Hermitian,
so a Hermitian Hamiltonian enters the theorem after multiplication by
negative i. The hypotheses on the local solver specify a bounded leaf
circuit for each translated clock. It is the same circuit for all
layouts, inherited denominators and active spans at that time.

Only the leaf and word-size polynomials enter the threshold on Q. The
workspace counts the complete physical bank, including the resident
labels and headers. The program is valid in both directions.
-/

@[expose] public section
noncomputable section

namespace CoulombDynamics.Partition.Window

open Execution ColorWord Model Matrix CoulombDynamics.Uniform
open scoped Classical Matrix.Norms.L2Operator

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1000000

variable {n N Q P w H m g : ℕ} {σ : Type} {T ξ : ℝ} {leaf : Overhead}

namespace LongClock

def whole (N : ℕ) : Span (Fin N) :=
  ⟨N,1,one_pos,Function.Embedding.refl _⟩

theorem whole_slots (N : ℕ) : (whole N).slots N = 2*N := Nat.div_one _

theorem whole_fits (N : ℕ) : (whole N).count ≤ (whole N).slots N := by
  rw [whole_slots]
  change N ≤ 2*N
  omega

variable (D : System n m g N w σ (Fin N))

theorem whole_valid (hN : 1 ≤ N) (hb : Bounded (2*N) P ξ T D.G) :
    D.Valid (whole N) Q P ξ T := by
  refine ⟨hN,whole_fits N,?_,?_⟩
  · change (N:ℝ) ≤ Load.cap Q ((N:ℝ) / (↑(1:ℕ) : ℝ))
    rw [Nat.cast_one,div_one,Load.cap]
    exact le_add_of_nonneg_right (by positivity)
  rw [whole_slots]
  change Bounded (2*N) P ξ T (roster (Function.Embedding.refl _) 1 D.G)
  rwa [roster_root]

theorem all_active (i : Fin n) : D.active (whole N) i := ⟨D.pack (.inl i),rfl⟩

def identify : Config n m g ≃ D.Data (whole N) where
  toFun x i := x i.val
  invFun x i := x ⟨i,all_active D i⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem underlying (T : ℝ) (x y : Config n m g) :
    D.target (whole N) T (identify D x) (identify D y) = path D.G T x y := by
  have he := congrFun (congrFun (D.inflate_target (whole N) T) x) y
  rw [Subsystem.inflate_apply,ite_eq_left] at he
  · change D.target (whole N) T (identify D x) (identify D y) =
      path (roster (Function.Embedding.refl _) 1 D.G) T x y at he
    rwa [roster_root] at he
  funext i
  exact False.elim (i.property (all_active D i.val))

/-- The actual data encoding, indexed by the original configuration. -/
def input (u : Overhead) (H : ℕ) : Config n m g ↪ Bits (Registers u H (2*N) w m g) :=
  (identify D).toEmbedding.trans
    (D.rootInput (whole N) u H (whole_fits N) (whole_slots N).le)

theorem complete (c : Fin (count Q T) → Driver leaf N Q P H m g w)
    (hQ : 4 ≤ Q) (hN : 1 ≤ N) (hξ : 0 ≤ ξ) (hξ' : ξ ≤ 1/256) (hT : 0 ≤ T)
    (hb : Bounded (2*N) P ξ T D.G)
    (hc : ∀ i, Ready (D.restart (start Q T i.val)) Q P ξ (gap Q T)
      (Real.exp (-(Q:ℝ)/4)) (c i).table) :
    let u := Driver.budget leaf
    let a := sequence c (show 0 < 2*N by omega) le_rfl
    let E := encode (input D u H)
    let e := totalError u N Q H T
    a.length ≤ count Q T*(2*N*u H) ∧
    RunsIn a (count Q T*(3^(treeDepth Q N+1)*u H)) ∧ Sends a 0 0 ∧
      ‖Program.eval a * E - E * path D.G T‖ ≤ e ∧
      ‖Program.eval (Program.inverse a) * E - E * (path D.G T)ᴴ‖ ≤ e := by
  let _ : DecidableEq (Fin N) := fun _ _ => Classical.propDecidable _
  have h := run D (whole N) c hQ (show 0 < 2*N by omega) le_rfl hξ hξ' hT
    (whole_valid D hN hb) (whole_slots N).le hc
  obtain ⟨hg,hd,hz,he,hi⟩ := h
  have hr := mul_nonneg (Nat.cast_nonneg (α:=ℝ) (count Q T))
    (perStep_nonneg (Driver.budget leaf) N Q H)
  refine ⟨hg,hd,hz,?_,?_⟩
  · exact ((Clean.of_operator he).reindex (identify D) (underlying D T)).operator hr
  · exact ((Clean.of_operator hi).reindex (identify D)
      (fun x y => congrArg star (underlying D T y x))).operator hr

end LongClock

open LongClock

/-- Arbitrary-duration compilation. The clock rounds up at rate
393216 Q². Its count is zero exactly at zero duration in the admitted
range. Each short program has the same registers and schedule budget. -/
theorem long_tree (leaf height : Overhead) :
    ∃ q₀ : ℕ, 128 ≤ q₀ ∧ ∀ {n N Q P w H m g : ℕ} {σ : Type} {T ξ : ℝ},
    ∀ D : System n m g N w σ (Fin N),
      1 ≤ N → q₀ ≤ Q → Q+1 ≤ w → w ≤ H → H ≤ height Q →
      m ≤ 2^H → g ≤ 2^H → 1 ≤ P → P ≤ Q+1 →
      0 ≤ T → Real.log (2*(N:ℝ)+T) ≤ (Q:ℝ)/64 →
      0 ≤ ξ → ξ ≤ 1/256 → Bounded (2*N) P ξ T D.G →
      ∀ q : Fin (count Q T) → Program (LeafBus Q w m g ⊕ Fin (leaf H)),
      (∀ i, (q i).length ≤ leaf H) →
      (∀ i, Ready (D.restart (start Q T i.val)) Q P ξ (gap Q T)
        (Real.exp (-(Q:ℝ)/4)) (q i)) →
      let u := Driver.budget leaf
      let E := encode (input D u H)
      let k := count Q T
      let d := k * (3^(treeDepth Q N+1) * u H)
      (k:ℝ) ≤ ((rate Q : ℝ)+1)*(1+T) ∧
      Fintype.card (Registers u H (2*N) w m g) ≤ 2*N*wireRate u H ∧
      ∃ a : Program (Registers u H (2*N) w m g),
        a.length ≤ k*(2*N*u H) ∧ RunsIn a d ∧ RunsIn (Program.inverse a) d ∧
        Nonempty (Walk (k*(2*N)) (2*u H+1) (u H+1) a) ∧
        Sends a 0 0 ∧
        ‖Program.eval a * E - E * path D.G T‖ ≤ Real.exp (-(Q:ℝ)/8) ∧
        ‖Program.eval (Program.inverse a) * E - E * (path D.G T)ᴴ‖ ≤
          Real.exp (-(Q:ℝ)/8) := by
  obtain ⟨q₀,h₀⟩ := exponential (Driver.budget leaf) height
  refine ⟨max 128 q₀,le_max_left ..,?_⟩
  intro n N Q P w H m g σ T ξ D hN hQ hw hw' hH hm hg hP hP' hT hlog hξ hξ' hb q hq hc
  have hN' := (sizes hN hT hlog).1
  have hk : 2*N < 2^w := hN'.trans_lt
    (Nat.pow_lt_pow_right (by decide : 1 < 2) (show Q < w from hw))
  have a : Dispatch.Costs.Room N Q P w H :=
    ⟨⟨by omega,by omega,hN,hk⟩,hN',hP',hw'⟩
  let c (i : Fin (count Q T)) : Driver leaf N Q P H m g w :=
    ⟨a,hm,hg,hP,q i,hq i,Instances.sends (hc i).idle⟩
  obtain ⟨hl,hd,hz,he,hi⟩ := complete D c (by omega) hN hξ hξ' hT hb hc
  have herr := h₀ (by omega : q₀ ≤ Q) hH hN hT hlog
  have hn : 0 < 2*N := by omega
  refine ⟨count_le hT Q,wires _ _ hw' hm hg,LongClock.sequence c hn le_rfl,
    hl,Instances.runs hd,Instances.runs hd.inverse,⟨walk c hn le_rfl⟩,
    Instances.sends hz,?_,?_⟩
  · exact Instances.error (he.trans herr)
  · exact Instances.error (hi.trans herr)

end CoulombDynamics.Partition.Window
