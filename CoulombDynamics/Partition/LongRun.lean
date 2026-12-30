module

public import CoulombDynamics.Partition.LongCount

/-!
# Executing consecutive tree programs on one bank of wires

The error proof telescopes through the ideal prefixes. Consequently
only the initial state needs clean scratch, even when a previous
approximate gate sequence has left a small nonzero component there.
-/

@[expose] public section
noncomputable section

namespace CoulombDynamics.Partition.Window

open Execution ColorWord Matrix CoulombDynamics.Uniform
open scoped Classical Matrix.Norms.L2Operator

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000

namespace LongClock

theorem chain {W α : Type} [Fintype W] [DecidableEq W] [Fintype α] [DecidableEq α]
    {e : α ↪ Bits W} {k g d : ℕ} {ε : ℝ} (a : Fin k → Program W)
    (U : ℕ → Matrix α α ℂ) (V : Fin k → Matrix α α ℂ)
    (h₀ : U 0 = 1) (hu : ∀ i, U i ∈ unitaryGroup α ℂ)
    (hm : ∀ i, V i * U i.val = U (i.val+1))
    (hg : ∀ i, (a i).length ≤ g) (hd : ∀ i, RunsIn (a i) d)
    (hz : ∀ i, Sends (a i) 0 0)
    (he : ∀ i, Clean e (fun _ => True) (a i) (V i) ε) :
    let p := (List.finRange k).flatMap a
    p.length ≤ k*g ∧ RunsIn p (k*d) ∧ Sends p 0 0 ∧
      Clean e (fun _ => True) p (U k) (k*ε) := by
  let f : ℕ → Program W := fun i => if h : i < k then a ⟨i,h⟩ else []
  have hf : (List.finRange k).flatMap a = (List.range k).flatMap f := by
    have hl : (List.finRange k).map Fin.val = List.range k := by
      apply List.ext_getElem <;> simp
    rw [← hl,List.flatMap_map]
    exact List.flatMap_congr (fun i _ => by simp [f])
  dsimp only
  rw [hf]
  suffices ∀ l ≤ k, let q := (List.range l).flatMap f
      q.length ≤ l*g ∧ RunsIn q (l*d) ∧ Sends q 0 0 ∧
      Clean e (fun _ => True) q (U l) (l*ε) from this _ le_rfl
  intro l
  induction l with
  | zero =>
    intro _
    simp only [List.range_zero,List.flatMap_nil,h₀,Nat.cast_zero,zero_mul]
    exact ⟨le_rfl,RunsIn.empty,by simp [Sends],Clean.nil _ _⟩
  | succ i ih =>
    intro hi
    let j : Fin k := ⟨i,hi⟩
    obtain ⟨h₁,h₂,h₃,h₄⟩ := ih (Nat.le_of_lt hi)
    dsimp only
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,
      show f i = a j from dite_eq_left hi,List.length_append,
      Nat.succ_mul,Nat.succ_mul,Nat.cast_succ,add_mul,one_mul,← hm j]
    exact ⟨Nat.add_le_add h₁ (hg j), h₂.serial (hd j), h₃.append (hz j),
      h₄.append (he j) (hu i) (fun _ _ => trivial)⟩

variable {n N Q P S w H m g : ℕ} {σ V : Type} {T ξ : ℝ} {leaf : Overhead}

/-- A leaf input supplies only the local table. The driver recursively
synthesizes all larger layouts. -/
def sequence (c : Fin (count Q T) → Driver leaf N Q P H m g w)
    (hS : 0 < S) (hs : S ≤ 2*N) : Program (Registers (Driver.budget leaf) H S w m g) :=
  (List.finRange _).flatMap (fun i => (c i).program hS hs)

def walk (c : Fin (count Q T) → Driver leaf N Q P H m g w)
    (hS : 0 < S) (hs : S ≤ 2*N) :
    Walk (count Q T*S) (2*Driver.budget leaf H+1) (Driver.budget leaf H+1)
      (sequence c hS hs) :=
  Walk.variableRows (f:=fun i => (c i).program hS hs) (u:=fun _ => S) (k:=1)
    (fun i => (c i).program_walk hS hs) (Nat.le_mul_of_pos_right _ hS) (by simp)

theorem run (D : System n m g N w σ V) (p : Span V)
    (c : Fin (count Q T) → Driver leaf N Q P H m g w)
    (hQ : 4 ≤ Q) (hS : 0 < S) (hs : S ≤ 2*N)
    (hξ : 0 ≤ ξ) (hξ' : ξ ≤ 1/256) (hT : 0 ≤ T)
    (hp : D.Valid p Q P ξ T) (hfit : p.slots N ≤ S)
    (hc : ∀ i, Ready (D.restart (start Q T i.val)) Q P ξ (gap Q T)
      (Real.exp (-(Q:ℝ)/4)) (c i).table) :
    let u := Driver.budget leaf
    let a := sequence c hS hs
    let E := encode (D.rootInput p u H hp.fits hfit)
    let e := totalError u N Q H T
    a.length ≤ count Q T*(S*u H) ∧
    RunsIn a (count Q T*(3^(treeDepth Q N+1)*u H)) ∧ Sends a 0 0 ∧
      ‖Program.eval a * E - E * D.target p T‖ ≤ e ∧
      ‖Program.eval (Program.inverse a) * E - E * (D.target p T)ᴴ‖ ≤ e := by
  let u := Driver.budget leaf
  let E := D.rootInput p u H hp.fits hfit
  let U (i : ℕ) := D.target p (start Q T i)
  let V (i : Fin (count Q T)) : Matrix (D.Data p) (D.Data p) ℂ :=
    (D.restart (start Q T i.val)).target p (gap Q T)
  have h₀ : U 0 = 1 := by simp [U,start_zero,System.target,path]
  have hm (i : Fin (count Q T)) : V i * U i.val = U (i.val+1) := by
    unfold V U
    rw [start_succ,D.restart_target]
  have he (i : Fin (count Q T)) :
      Clean E (fun _ => True) ((c i).program hS hs) (V i) (perStep u N Q H) := by
    obtain ⟨h₁,h₂⟩ := interval hQ hT i.isLt
    have h : (c i).Conditions (D.restart (start Q T i.val)) ξ (gap Q T) :=
      ⟨hξ,hξ',gap_nonneg hT _,gap_le hQ,hc i⟩
    exact Clean.of_operator (h.output hS hs p (hp.restart h₁ h₂) hfit)
  obtain ⟨hg,hd,hz,hh⟩ := chain (fun i => (c i).program hS hs) U V h₀
    (fun i => D.target_unitary p _) hm (fun i => (c i).program_length hS hs)
    (fun i => (c i).program_depth hS hs) (fun i => (c i).program_idle hS hs) he
  rw [show U (count Q T) = D.target p T by unfold U; rw [finish hQ hT]] at hh
  have hpos := mul_nonneg (Nat.cast_nonneg (α:=ℝ) (count Q T)) (perStep_nonneg u N Q H)
  refine ⟨hg,hd,hz,hh.operator hpos,?_⟩
  exact (hh.inverse (D.target_unitary p T) (S':=fun _ => True) (fun _ _ => trivial)).operator hpos

end LongClock

end CoulombDynamics.Partition.Window
