module

public import CoulombDynamics.Uniform.Stream.ClockSync
public import CoulombDynamics.Uniform.Stream.ClockRead

/-!
# Independent signed answers for each occurrence of a delay
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Uniform.Clock

open Execution Model Returns Returns.Streaming Stream.Cursor


open CoulombDynamics.Frame (DyadicSample unitError physicalPrefactor)

variable {n m g C L a K : ℕ} {P : Parameters} {T ε : ℝ} {r : Overhead}

/-- Two integer readings. Bounds are checked at the numeric interface.
The default branch cannot be taken on valid samples. -/
def clampPacket (C L a : ℕ) (u v : ℤ) : Packet C L a :=
  if h : u.natAbs < 2^(clockWidth L (L+7) a+1) ∧ v.natAbs < 2^keyBits C L then
    ⟨u,v,h.1,h.2⟩
  else
    ⟨0,0,by simp,by simp⟩

/-- A mathematical specification of a packet, with no consistency
requirement across intervals of the same length. -/
structure DelayInput (C L a : ℕ) where
  gap : ℝ
  pos : 0 < gap
  bound : gap ≤ 2^L
  low : DyadicSample (L+7+a+1) gap
  high : DyadicSample (fine C L) gap

def DelayInput.packet (x : DelayInput C L a) := clampPacket C L a x.low.code x.high.code

def DelayInput.item (x : DelayInput C L a) : Item (L+7) a :=
  ⟨x.gap,x.pos,x.low,x.high.code⟩

theorem DelayInput.fits (x : DelayInput C L a) :
    x.low.code.natAbs < 2^(clockWidth L (L+7) a+1) ∧ x.high.code.natAbs < 2^keyBits C L :=
  ⟨(sample_code_bound x.low ((abs_of_pos x.pos).le.trans x.bound)).trans_lt
    (Nat.pow_lt_pow_right (by decide) (by unfold clockWidth; omega)),
    (key_exact x.high x.pos.le x.bound).2⟩

theorem DelayInput.decode (x : DelayInput C L a) (ha : a ≤ L) :
    (x.packet.decode ha).1.val = word x.item ∧
    (x.packet.decode ha).2 = toKey C L x.high.code := by
  rw [Packet.decode_eq,packet,clampPacket,dite_eq_left x.fits]
  refine ⟨?_,rfl⟩
  have hx := x.fits.1
  exact Nat.mod_eq_of_lt (by omega : x.low.code.toNat < 2^(clockWidth L (L+7) a+1))

/-- A total extension for the proof of the generic pass lemma. On the
actual input it reduces to the given signed integer. -/
private def extendSample (b : ℕ) (h : ℝ) (k : ℤ) : DyadicSample b h :=
  if he : |h - gridValue b k| ≤ unitError b then ⟨k,he⟩ else .ofFloor b h

private theorem extend_eq {h : ℝ} {b : ℕ} (x : DyadicSample b h) :
    (extendSample b h x.code).code = x.code := by rw [extendSample,dite_eq_left x.close]

private def selected (F : Provider n m g C L r) : Body (Register n m g (r L)) :=
  fun h i => F (toKey C L (extendSample (fine C L) h i).code)

private theorem Valid.selected {F : Provider n m g C L r}
    (hF : Valid P T (ε/2/K/3) F) (hi : FinalTime.Instance P n m C T ε) (hk : 1 ≤ K)
    (hL : outputLog n m T (ε/2) K ≤ L) :
    Handles P T ε K r L (Clock.selected F) ∧
      ∀ h, 0 < h → h ≤ T → ∀ i, Program.Printable (r L) (Clock.selected F h i).emit := by
  have he := hi.accuracy
  have he' := hi.tol
  have hlog := (outputLog_sufficient n m hi.time (by linarith : 0 < ε/2) hk).trans hL
  obtain ⟨hd,hd'⟩ := per_cut hk (by linarith : 0 < ε/2) (by linarith)
  have hcall (h : ℝ) (hh : 0 < h) (hu : h ≤ T) (i : ℤ) :=
    hF.call hi.electrons hi.cutoff hi.admissible hd hd' hlog hh.le hu (extendSample _ h i)
  exact ⟨fun h hh hu i => (hcall h hh hu i).1,fun h hh hu i => (hcall h hh hu i).2⟩

private theorem Board.selected (B : Board n m g C L a r) (u : List (DelayInput C L a)) :
    (u.map DelayInput.packet).map B.requestOf =
      requests (Clock.selected B.provider.base) (u.map DelayInput.item) := by
  rw [requests,List.map_map,List.map_map]
  apply List.map_congr_left
  intro x _
  refine Prod.ext (x.decode B.size).1 ?_
  change B.provider.base (x.packet.decode B.size).2 =
    B.provider.base (toKey C L (extendSample (fine C L) x.gap x.high.code).code)
  rw [(x.decode B.size).2,extend_eq]

theorem Board.observations (B : Board n m g C L a r)
    (hi : FinalTime.Instance P n m C T ε) (hk : 1 ≤ K) (hK : K ≤ 2^a)
    (hL : outputLog n m T (ε/2) K ≤ L)
    (hF : Valid P T (ε/2/K/3) B.provider.base)
    (f : DyadicSample (L+7) (physicalPrefactor P)) (hf : B.code = f.code)
    (u : List (DelayInput C L a)) (hlen : u.length = K)
    (hsum : (u.map DelayInput.gap).sum = T) :
    ∃ l k, B.Agreement P ε (u.map DelayInput.gap) (u.map DelayInput.packet) l k := by
  have he := hi.accuracy
  have hl : budgetLog n m T ε ≤ L := (log_mono n m hi.time le_rfl
    (by linarith : 0 < ε/2) (by linarith : ε/2 ≤ ε)).trans (by unfold outputLog at hL; omega)
  have hk' := hK.trans (Nat.pow_le_pow_right (by decide) B.size)
  let v := u.map DelayInput.item
  have hd : v.map Item.delay = u.map DelayInput.gap := by unfold v; rw [List.map_map]; rfl
  have ht : elapsed v = T := by rw [elapsed,hd,hsum]
  have hn : v.length = K := (List.length_map _).trans hlen
  obtain ⟨hcall,hsrc⟩ := hF.selected hi hk hL
  obtain ⟨l,h⟩ := pass_le hi hk hK hL (Clock.selected B.provider.base) hcall f B.mode v ht hn
  have hr := h.exact
  rw [hd,ht,hn] at hr
  have hx := h.pass.emit hi.electrons
  rw [ht,hn] at hx
  have hs : Reserved P B.mode ε (FinalTime.operationError (overhead r) L) (charge r L) l :=
    ⟨h.pass.sources (source _ _ ht hsrc),by unfold FinalTime.operationError; positivity,ε/2,h.reserve⟩
  have hh := h.pass
  rw [← hf] at hh
  refine ⟨l,B.agreement hi.electrons f hf (B.selected u) hd hh ?_ hs ?_⟩
  · rw [List.length_map,hlen,hsum]
    exact hr
  rw [List.length_map,hlen,hsum]
  exact hx.traffic hi hl hk hk'

end CoulombDynamics.Uniform.Clock
