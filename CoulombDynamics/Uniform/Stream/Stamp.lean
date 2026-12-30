module

public import CoulombDynamics.Uniform.Stream.Observed
public import CoulombDynamics.Uniform.StampDiff

/-!
# Turning absolute timestamps into individual delay packets
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Uniform.Clock

open Execution Model Returns Returns.Streaming Stream.Cursor


open CoulombDynamics.Frame (DyadicSample unitError)

variable {C L a : ℕ} {t h : ℝ} {gaps : List ℝ}

/-- Signed samples of one output time, with two guard bits at each precision. -/
structure Stamp where
  low : ℤ
  high : ℤ

namespace Stamp

def ValidAt (C L a : ℕ) (t : ℝ) (s : Stamp) :=
  |t - gridValue (L+7+a+1+2) s.low| ≤ unitError (L+7+a+1+2) ∧
  |t - gridValue (fine C L+2) s.high| ≤ unitError (fine C L+2)

def zero : Stamp := ⟨0,0⟩

theorem initial (C L a : ℕ) : ValidAt C L a 0 zero := by
  simp only [ValidAt,zero,gridValue,Int.cast_zero,zero_div,sub_self,abs_zero]
  exact ⟨(Frame.unitError_pos _).le,(Frame.unitError_pos _).le⟩

/-- The controller keeps the preceding pair and reads just one new pair. -/
def difference (C L a : ℕ) (x y : Stamp) : Packet C L a :=
  clampPacket C L a (stampDiff x.low y.low) (stampDiff x.high y.high)

def packetsFrom (C L a : ℕ) (x : Stamp) : List Stamp → List (Packet C L a)
  | [] => []
  | y::tail => difference C L a x y :: packetsFrom C L a y tail

theorem length (C L a : ℕ) (x : Stamp) (u : List Stamp) :
    (packetsFrom C L a x u).length = u.length := by
  induction u generalizing x with
  | nil => rfl
  | cons y u ih => rw [packetsFrom,List.length_cons,List.length_cons,ih]

/-- Earlier calls do not depend on the unread suffix. -/
theorem take (C L a : ℕ) (x : Stamp) (u : List Stamp) (i : ℕ) :
    (packetsFrom C L a x u).take i = packetsFrom C L a x (u.take i) := by
  induction u generalizing x i with
  | nil => simp [packetsFrom]
  | cons y u ih => cases i <;> simp [packetsFrom,ih]

theorem fits {x : Stamp} (hx : ValidAt C L a t x) (ht : 0 ≤ t) (hu : t ≤ 2^L) :
    x.low.natAbs ≤ 2^(L+1+(L+7+a+1+2)) ∧ x.high.natAbs ≤ 2^(L+1+(fine C L+2)) :=
  ⟨sample_code_bound (⟨x.low,hx.1⟩ : DyadicSample (L+7+a+1+2) t)
    ((abs_of_nonneg ht).le.trans hu),
    sample_code_bound (⟨x.high,hx.2⟩ : DyadicSample (fine C L+2) t)
    ((abs_of_nonneg ht).le.trans hu)⟩

/-- Each input pair names the absolute time at the next requested cut. -/
def Names (C L a : ℕ) (t : ℝ) : List ℝ → List Stamp → Prop
  | [],[] => True
  | h::hs,y::ys => ValidAt C L a (t+h) y ∧ Names C L a (t+h) hs ys
  | _,_ => False

theorem names_length {u : List Stamp} (h : Names C L a t gaps u) :
    u.length = gaps.length := by
  induction gaps generalizing t u with
  | nil => cases u <;> simp [Names] at *
  | cons x xs ih =>
    cases u with
    | nil => simp [Names] at h
    | cons y ys => exact congrArg Nat.succ (ih h.2)

def readTimes (C L a : ℕ) (s : ∀ t : ℝ, ∀ b, DyadicSample b t) :
    ℝ → List ℝ → List Stamp
  | _,[] => []
  | t,h::hs =>
    ⟨(s (t+h) (L+7+a+1+2)).code,(s (t+h) (fine C L+2)).code⟩ :: readTimes C L a s (t+h) hs

theorem readTimes_names (C L a : ℕ) (s : ∀ t : ℝ, ∀ b, DyadicSample b t)
    (t : ℝ) (gaps : List ℝ) : Names C L a t gaps (readTimes C L a s t gaps) := by
  induction gaps generalizing t with
  | nil => trivial
  | cons x xs ih =>
    rw [readTimes,Names]
    exact ⟨⟨(s _ _).close,(s _ _).close⟩,ih _⟩

theorem available (C L a : ℕ) (t : ℝ) (gaps : List ℝ) : ∃ u, Names C L a t gaps u :=
  ⟨_,readTimes_names C L a (fun x b => .ofFloor b x) t gaps⟩

def Sized (C L a : ℕ) (x : Stamp) :=
  x.low.natAbs ≤ 2^(L+1+(L+7+a+1+2)) ∧ x.high.natAbs ≤ 2^(L+1+(fine C L+2))

theorem Names.sized {u : List Stamp} (h : Names C L a t gaps u)
    (pos : ∀ v ∈ gaps, 0 < v) (ht : 0 ≤ t) (hm : t + gaps.sum ≤ 2^L) :
    ∀ x ∈ u, Sized C L a x := by
  induction gaps generalizing t u with
  | nil => cases u <;> simp [Names] at *
  | cons v vs ih =>
    cases u with
    | nil => simp
    | cons y ys =>
      have hv := (pos v List.mem_cons_self).le
      have hp := fun z hz => pos z (List.mem_cons_of_mem v hz)
      rw [List.sum_cons,← add_assoc] at hm
      rw [Names] at h
      have hb := List.sum_nonneg (l:=vs) (fun z hz => (hp z hz).le)
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact fits h.1 (add_nonneg ht hv) (by linarith)
      exact ih h.2 hp (add_nonneg ht hv) hm x hx

theorem observations {x : Stamp} {u : List Stamp}
    (hx : ValidAt C L a t x) (hu : Names C L a t gaps u)
    (pos : ∀ v ∈ gaps, 0 < v) (hm : ∀ v ∈ gaps, v ≤ 2^L) :
    ∃ d : List (DelayInput C L a), d.map DelayInput.gap = gaps ∧
      d.map DelayInput.packet = packetsFrom C L a x u := by
  induction gaps generalizing t x u with
  | nil =>
    cases u with
    | nil => exact ⟨[],rfl,rfl⟩
    | cons => simp [Names] at hu
  | cons v vs ih =>
    cases u with
    | nil => simp [Names] at hu
    | cons y ys =>
      rw [Names] at hu
      let z : DelayInput C L a :=
        ⟨v,pos v List.mem_cons_self,hm v List.mem_cons_self,
          intervalSample (⟨x.low,hx.1⟩ : DyadicSample (L+7+a+1+2) t) ⟨y.low,hu.1.1⟩,
          intervalSample (⟨x.high,hx.2⟩ : DyadicSample (fine C L+2) t) ⟨y.high,hu.1.2⟩⟩
      obtain ⟨d,hd,hp⟩ := ih hu.1 hu.2
        (fun k hk => pos k (List.mem_cons_of_mem _ hk))
        (fun k hk => hm k (List.mem_cons_of_mem _ hk))
      refine ⟨z::d,?_,?_⟩
      · rw [List.map_cons,hd]
      rw [List.map_cons,hp]
      rfl

end Stamp

end CoulombDynamics.Uniform.Clock
