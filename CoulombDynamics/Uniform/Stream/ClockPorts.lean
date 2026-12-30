module

public import CoulombDynamics.Uniform.Stream.ClockProvider
public import CoulombDynamics.Uniform.Stream.ClockEmit

/-!
# Reading two integer words per gap

After the queries, the online loop takes only the accumulator word and
the finite key of the laboratory provider. The fold consumes both in
the current iteration and retains neither. It can stop at any cut.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Uniform.Clock

open Execution Model Returns Returns.Streaming
open CoulombDynamics.Frame (DyadicSample)

variable {n m g C L K a : ℕ} {P : Parameters} {T h δ ε : ℝ} {r : Overhead} {W β : Type}

abbrev Ports (C L a : ℕ) :=
  Fin (2^(clockWidth L (L+7) a+1)) × Key C L

def parse (C L a : ℕ) (low high : ℤ) : Ports C L a :=
  (⟨low.toNat % 2^(clockWidth L (L+7) a+1),Nat.mod_lt _ (Nat.two_pow_pos _)⟩,
    toKey C L high)

def query (C L a : ℕ) (s : ∀ h : ℝ, Supply P h) (h : ℝ) : Ports C L a :=
  parse C L a ((s h).time (L+7+a+1)).code ((s h).time (fine C L)).code

theorem query_eq (C a : ℕ) (s : ∀ h : ℝ, Supply P h) (hh : 0 ≤ h) (hu : h ≤ (2:ℝ)^L) :
    let z := query C L a s h
    z.1.val = ((s h).time (L+7+a+1)).code.toNat ∧
    instant z.2 = ((s h).time (fine C L)).down ∧
    ((s h).time (L+7+a+1)).code.natAbs < 2^(clockWidth L (L+7) a+1) ∧
    ((s h).time (fine C L)).code.natAbs < 2^(keyBits C L) := by
  have hx := key_exact ((s h).time (fine C L)) hh hu
  have hy := sample_code_bound ((s h).time (L+7+a+1)) ((abs_of_nonneg hh).le.trans hu)
  have hz : ((s h).time (L+7+a+1)).code.natAbs < 2^(clockWidth L (L+7) a+1) :=
    hy.trans_lt (Nat.pow_lt_pow_right (by decide) (by unfold clockWidth; omega))
  exact ⟨Nat.mod_eq_of_lt (by omega),hx.1,hz,hx.2⟩

def requestAt (F : Provider n m g C L r) (z : Ports C L a) :
    Request (Register n m g (r L)) := (z.1.val,F z.2)

theorem ask_eq (F : Provider n m g C L r) (a : ℕ) (s : ∀ h : ℝ, Supply P h)
    (hh : 0 ≤ h) (hu : h ≤ (2:ℝ)^L) :
    ask L a (consult F s) s h = requestAt F (query C L a s h) :=
  Prod.ext (query_eq C a s hh hu).1.symm rfl

def feedPorts (D : Reader (Register n m g (r L))) (F : Provider n m g C L r)
    (receive : β → Event (Register n m g (r L)) → β) (u : β) (input : List (Ports C L a)) :=
  (input.foldl (fun x z => D.consume receive x (requestAt F z)) (0,u)).2

theorem feed_consult (D : Reader (Register n m g (r L))) (F : Provider n m g C L r)
    (a : ℕ) (s : ∀ h : ℝ, Supply P h) (receive : β → Event (Register n m g (r L)) → β)
    (u : β) (gaps : List ℝ) (hv : ∀ h ∈ gaps, 0 ≤ h ∧ h ≤ (2:ℝ)^L) :
    feedPorts D F receive u (gaps.map (query C L a s)) =
      incoming D L a (consult F s) s receive u gaps := by
  have he : gaps.map (requestAt F ∘ query C L a s) = gaps.map (ask L a (consult F s) s) :=
    List.map_congr_left (fun h hh => (ask_eq F a s (hv h hh).1 (hv h hh).2).symm)
  rw [← List.map_map] at he
  have he' := congrArg (D.send receive u) he
  simp only [Reader.send,List.foldl_map] at he'
  rw [feedPorts,List.foldl_map]
  exact he'

variable {mode : Picture} {F : Provider n m g C L r} {l : Run n m g (r L)}
    {D : Reader (Register n m g (r L))}

theorem Ledger.from_ports (s : ∀ h : ℝ, Supply P h) (gaps : List ℝ)
    (pos : ∀ h ∈ gaps, 0 < h) (ht : gaps.sum ≤ (2:ℝ)^L)
    (hl : Ledger D (consult F s) P mode δ 0 0 (schedule L a gaps pos s) l) (i : ℕ)
    (consume : β → Option (Gate (Register n m g (r L))) → β) (u : β) :
    feedPorts D F (updateEvent consume) u ((gaps.map (query C L a s)).take i) =
      (marked (l.take i)).foldl consume u := by
  rw [← List.map_take,feed_consult,hl.supplied_prefix s gaps pos]
  intro h hh
  have hv := List.mem_of_mem_take hh
  refine ⟨(pos _ hv).le,le_trans ?_ ht⟩
  obtain ⟨x,y,hxy⟩ := List.append_of_mem hv
  rw [hxy,List.sum_append,List.sum_cons]
  have hx := List.sum_nonneg (l:=x) (fun t h => (pos t (by simp [hxy,h])).le)
  have hy := List.sum_nonneg (l:=y) (fun t h => (pos t (by simp [hxy,h])).le)
  linarith

end CoulombDynamics.Uniform.Clock
