module

public import CoulombDynamics.Uniform.Stream.ReturnTimes

/-!
# A common dispatch limit for variable-duration calls

The runtime uses the same numeric limit for every call. The accounting
for an individual call only charges active steps up to its first halt.
In particular, no rounded duration or real inequality is consulted to
set the clock or the radix of the controller.
-/

@[expose] public section
namespace CoulombDynamics.Uniform.Clock

open Execution Stream.Cursor FinalTime.Builder FinalTime

variable {α β : Type} {N r m L : ℕ} {p : List α} {s : Stream α}

def limit (r : Overhead) (L : ℕ) := 2^(gateExponent r L+2)-1

theorem limit_fits (f g : Overhead) (hl : 1 ≤ L) :
    Walk.cursorBits (limit f L) (g L) (g L) ≤ stackPrice f g L := by
  rw [Walk.cursorBits,stackPrice_eq]
  refine Nat.mul_le_mul_right _ (Walk.digitBits_le ?_ ((g+4).bits L hl))
  unfold limit
  have := Nat.two_pow_pos (gateExponent f L+2)
  omega

def events (N r : ℕ) (s : Stream α) :=
  reports (Walk.radix N r) s (Walk.fuel N r) 1

def batch (N r : ℕ) (s : Stream α) (receive : β → Dispatch α → β) (u : β) :=
  serve (Walk.radix N r) s receive (Walk.fuel N r) 1 u

def cost (l : List (Dispatch α)) := l.length + (l.map Dispatch.access).sum

theorem cost_append (l t : List (Dispatch α)) : cost (l++t) = cost l + cost t := by
  simp only [cost,List.length_append,List.map_append,List.sum_append]
  omega

theorem batch_eq (N r : ℕ) (s : Stream α) (receive : β → Dispatch α → β) (u : β) :
    (batch N r s receive u).1 = (events N r s).foldl receive u := by
  rw [batch,serve_eq]
  rfl

structure Checked (N r m : ℕ) (s : Stream α) (p : List α) : Prop where
  output : (events N r s).filterMap Dispatch.out = p
  small : ∀ a ∈ events N r s, a.access ≤ 3*r+1
  bill : cost (events N r s) ≤ (m+1)*(r*(r+2)*(3*r+2))
  reset : ∀ {β : Type} (receive : β → Dispatch α → β) (u : β),
    (batch N r s receive u).2 = 0
  bank : ∀ {β : Type} (receive : β → Dispatch α → β) (u : β) (k : ℕ),
    (serve (Walk.radix N r) s receive k 1 u).2 < 2^Walk.cursorBits N r r

theorem check (x : Walk m r r p) (h : m ≤ N) : Checked N r m x.code p := by
  let y := x.mono h le_rfl le_rfl
  have hl : (events N r x.code).length ≤ Walk.fuel m r := y.events_spec.2.le.trans x.enough
  have hb : ∀ a ∈ events N r x.code, Within r r a := y.one_event
  refine ⟨y.events_spec.1,fun a ha => (hb a ha).access.trans (by omega),?_,?_,?_⟩
  · have hs := access_le _ hb
    have he : (2*r+1+r)+1 = 3*r+2 := by omega
    rw [cost,← he,← Nat.mul_assoc,← Nat.mul_assoc]
    calc
      _ ≤ (events N r x.code).length * ((2*r+1+r)+1) := by rw [Nat.mul_succ]; omega
      _ ≤ _ := Nat.mul_le_mul_right _ hl
  · intro β receive u
    exact congrArg Prod.snd (y.send_eq receive u)
  exact fun receive u k => y.send_bank receive u k

end CoulombDynamics.Uniform.Clock
