module

public import CoulombDynamics.Uniform.Stream.ClockSymbols
public import CoulombDynamics.Uniform.Stream.TraceRender

/-!
# Framing and accounting for the actual two-word reader

The labelled cursor stops at the same clock step as the bare cursor.
At every intermediate visit its bank is identical. The total cost
also counts the two input requests and the signed parsing operation.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Uniform.Clock.Board

open Execution Model Returns Returns.Streaming Stream.Cursor
open Rotation Rotation.Interpreter
open CoulombDynamics.Frame (DyadicSample physicalPrefactor)

variable {α β γ : Type} {n m g C L a : ℕ} {P : Parameters} {r : Overhead}
  (B : Board n m g C L a r)

theorem relay_bank {s : Stream α} {t : Stream β} {h : α → β} (p : Stream.Port s)
    (he : s.map h = t) (b : ℕ) (receive : γ → Dispatch α → γ) (u : γ) (j : ℕ) :
    (p.relay b receive j u).2 = (serve b t (fun _ _ => ()) j 1 ()).2 := by
  rw [Stream.Port.relay,p.read_eq,Stream.Port.pump_eq,serve_eq,serve_eq,← he]
  simp only
  generalize (1:ℕ) = z
  induction j generalizing z with
  | zero => rfl
  | succ j ih =>
    simp only [drive,dispatch_map,Dispatch.bank_map]
    split
    · rfl
    exact ih _

def Safe (p : List (Packet C L a)) : Prop :=
  ∀ u q t, p = u ++ q::t →
    let z := B.reference.carry 0 (u.map B.requestOf)
    let b := Walk.radix B.reference.cap B.reference.rate
    let k := Walk.fuel B.reference.cap B.reference.rate
    z ≤ 2^clockWidth L (L+7) a ∧ (B.clock z q .prev) ≤ 2^clockWidth L (L+7) a ∧
    ∀ {γ : Type} (receive : γ → Report n m g L r → γ) (v : γ),
      ((B.port z q).relay b receive k v).2 = 0 ∧
      ∀ j, ((B.port z q).relay b receive j v).2 < 2^memory r L

theorem safe {p : List (Packet C L a)}
    (f : DyadicSample (L+7) (physicalPrefactor P)) (hf : B.code = f.code)
    (h : B.reference.Ready 0 (p.map B.requestOf) (memory r L)) :
    B.Safe p := by
  intro u q t he
  let z := B.reference.carry 0 (u.map B.requestOf)
  obtain ⟨hz,hy,hn,hh,hk⟩ := h (u.map B.requestOf) (B.requestOf q) (t.map B.requestOf)
    (by rw [he,List.map_append,List.map_cons])
  refine ⟨hz,hn,?_⟩
  intro γ receive v
  have hx := relay_bank (B.port z q) (B.row_eq f hf hz hy)
    (Walk.radix B.reference.cap B.reference.rate) receive v
  exact ⟨(hx _).trans (hh (fun _ _ => ()) ()),fun j =>
    (hx j).trans_lt (hk (fun _ _ => ()) () j)⟩

def Priced (P : Parameters) (gaps : List ℝ) (p : List (Packet C L a)) : Prop :=
  B.Safe p ∧ (∀ e ∈ B.log 0 p, e.access ≤ 3*B.reference.rate+1) ∧
  ((cost (B.log 0 p) + p.length * (time + portTime) : ℕ) : ℝ) ≤
    returnBound (portFee r L) n m gaps.length P gaps.sum

variable {p : List (Packet C L a)} {δ : ℝ} {F : Body (W n m g L r)}
    {items : List (Item (L+7) a)} {l : Run n m g (r L)}

theorem priced (hn : 1 ≤ n) (gaps : List ℝ)
    (f : DyadicSample (L+7) (physicalPrefactor P)) (hf : B.code = f.code)
    (he : p.map B.requestOf = requests F items)
    (hg : items.map Item.delay = gaps)
    (h : Ledger (r:=r) B.reference F P B.mode δ 0 0 items l) : B.Priced P gaps p := by
  have hr : B.reference.Ready 0 (p.map B.requestOf) (memory r L) := he.symm ▸ h.ready
  refine ⟨B.safe f hf hr,?_,?_⟩
  · intro e he'
    have hu := List.mem_map_of_mem (f:=Dispatch.map (Option.map Tagged.gate)) he'
    rw [B.log_eq f hf hr,he] at hu
    exact h.local_cost _ hu
  have hs : p.length = items.length := by simpa only [requests,List.length_map] using congrArg List.length he
  rw [B.log_cost f hf hr,he,hs,← hg,List.length_map]
  exact h.total_with_ports hn

theorem prefixes (f : DyadicSample (L+7) (physicalPrefactor P)) (hf : B.code = f.code)
    (he : p.map B.requestOf = requests F items)
    (h : Ledger (r:=r) B.reference F P B.mode δ 0 0 items l) (i : ℕ) :
    (B.symbols (p.take i)).map (Option.map interpret) = marked (l.take i) := by
  have hr : B.reference.Ready 0 (p.map B.requestOf) (memory r L) := he.symm ▸ h.ready
  rw [B.symbols_eq f hf (B.ready_take hr i),List.map_take,he,← h.prefixes]
  simp only [requests,List.map_take]

end CoulombDynamics.Uniform.Clock.Board
