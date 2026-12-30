module

public import CoulombDynamics.Uniform.Stream.ClockUniform

/-!
# Streaming from signed packets with a single parsing tick

The data of a packet are the two signed answers. Their width bounds
and the proofs relating the answers to physical times do not enter
the parsing instruction sequence.
-/

@[expose] public section
namespace CoulombDynamics.Uniform.Clock

open Execution Model Returns Returns.Streaming

structure Packet (C L a : ℕ) where
  low : ℤ
  high : ℤ
  fitsLow : low.natAbs < 2^(clockWidth L (L+7) a+1)
  fitsHigh : high.natAbs < 2^keyBits C L

variable {n m g C L a : ℕ} {P : Parameters} {h : ℝ} {r : Overhead}

def Packet.decode (ha : a ≤ L) (p : Packet C L a) : Ports C L a :=
  let u := readPair C L p.low p.high
  let h := readPair_parse ha p.fitsLow p.fitsHigh
  (⟨u .low,h.1.trans_lt (parse C L a p.low p.high).1.isLt⟩,
   ⟨u .high,h.2.trans_lt (parse C L a p.low p.high).2.isLt⟩)

theorem Packet.decode_eq (ha : a ≤ L) (p : Packet C L a) :
    p.decode ha = parse C L a p.low p.high :=
  let h := readPair_parse ha p.fitsLow p.fitsHigh
  Prod.ext (Fin.ext h.1) (Fin.ext h.2)

def answer (C a : ℕ) (s : ∀ h : ℝ, Supply P h) (hh : 0 ≤ h) (hu : h ≤ (2:ℝ)^L) :
    Packet C L a :=
  let u := query_eq C a s hh hu
  ⟨((s h).time (L+7+a+1)).code,((s h).time (fine C L)).code,u.2.2.1,u.2.2.2⟩

theorem answer_eq (C : ℕ) (ha : a ≤ L) (s : ∀ h : ℝ, Supply P h)
    (hh : 0 ≤ h) (hu : h ≤ (2:ℝ)^L) :
    (answer C a s hh hu).decode ha = query C L a s h :=
  Packet.decode_eq ha _

def feedPackets (D : Reader (Register n m g (r L))) (F : Provider n m g C L r)
    (ha : a ≤ L) {β : Type} (receive : β → Event (Register n m g (r L)) → β) (u : β)
    (input : List (Packet C L a)) :=
  (input.foldl (fun x v => D.consume receive x (requestAt F (v.decode ha))) (0,u)).2

theorem feedPackets_eq (D : Reader (Register n m g (r L))) (F : Provider n m g C L r)
    (ha : a ≤ L) {β : Type} (receive : β → Event (Register n m g (r L)) → β) (u : β)
    (input : List (Packet C L a)) :
    feedPackets D F ha receive u input =
      feedPorts D F receive u (input.map (Packet.decode ha)) := by
  rw [feedPorts,List.foldl_map]
  rfl

theorem time_le_sum (gaps : List ℝ) (pos : ∀ h ∈ gaps, 0 < h)
    (hh : h ∈ gaps) : h ≤ gaps.sum := by
  obtain ⟨x,y,hxy⟩ := List.append_of_mem hh
  rw [hxy,List.sum_append,List.sum_cons]
  have hx := List.sum_nonneg (l:=x) (fun t h => (pos t (by simp [hxy,h])).le)
  have hy := List.sum_nonneg (l:=y) (fun t h => (pos t (by simp [hxy,h])).le)
  linarith

def packets (C a : ℕ) (s : ∀ h : ℝ, Supply P h) (gaps : List ℝ)
    (pos : ∀ h ∈ gaps, 0 < h) (ht : gaps.sum ≤ (2:ℝ)^L) : List (Packet C L a) :=
  gaps.attach.map fun v => answer C a s (pos v.val v.property).le
    ((time_le_sum gaps pos v.property).trans ht)

theorem packets_eq (C : ℕ) (ha : a ≤ L) (s : ∀ h : ℝ, Supply P h) (gaps : List ℝ)
    (pos : ∀ h ∈ gaps, 0 < h) (ht : gaps.sum ≤ (2:ℝ)^L) :
    (packets C a s gaps pos ht).map (Packet.decode ha) = gaps.map (query C L a s) := by
  rw [packets,List.map_map]
  simp only [Function.comp_def,answer_eq]
  exact List.attach_map_val

variable {mode : Picture} {F : Provider n m g C L r} {l : Run n m g (r L)}
    {D : Reader (Register n m g (r L))} {δ : ℝ}

theorem Ledger.from_packets (ha : a ≤ L) (s : ∀ h : ℝ, Supply P h) (gaps : List ℝ)
    (pos : ∀ h ∈ gaps, 0 < h) (ht : gaps.sum ≤ (2:ℝ)^L)
    (hl : Ledger D (consult F s) P mode δ 0 0 (schedule L a gaps pos s) l) (i : ℕ)
    {β : Type} (consume : β → Option (Gate (Register n m g (r L))) → β) (u : β) :
    feedPackets D F ha (updateEvent consume) u ((packets C a s gaps pos ht).take i) =
      (marked (l.take i)).foldl consume u := by
  rw [feedPackets_eq,List.map_take,packets_eq,hl.from_ports s gaps pos ht]

end CoulombDynamics.Uniform.Clock
