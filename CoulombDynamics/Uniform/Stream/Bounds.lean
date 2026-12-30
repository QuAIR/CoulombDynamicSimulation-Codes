module

public import CoulombDynamics.Uniform.Stream.Core

/-!
# Local bursts, stack depth and total node visits

Every attempted call costs a visit, including empty leaves and empty
loops. The visit budget therefore bounds every loop index. The length
of emitted code is charged separately through the maximum local burst.
-/

@[expose] public section
namespace CoulombDynamics.Uniform.Stream

variable {α β : Type} {n b d v b' d' v' : ℕ} {p : List α}
    {s t : Stream α} {f : Fin n → Stream α}

def visits : Stream α → ℕ
  | .leaf _ => 1
  | .append s t => s.visits + t.visits + 1
  | .loop _ f => (∑ i, (f i).visits) + 1

def Fits (b : ℕ) : Stream α → ℕ → Prop
  | .leaf p, _ => p.length ≤ b
  | .append s t, d => 0 < d ∧ s.Fits b (d-1) ∧ t.Fits b (d-1)
  | .loop _ f, d => 0 < d ∧ ∀ i, (f i).Fits b (d-1)

structure Bound (s : Stream α) (b d v : ℕ) : Prop where
  fits : s.Fits b d
  nodes : s.visits ≤ v

theorem visits_pos (s : Stream α) : 0 < s.visits := by
  cases s <;> simp [visits]

theorem loop_visits (n : ℕ) (f : Fin n → Stream α) : n < (loop n f).visits := by
  rw [visits,Nat.lt_succ_iff]
  have h : ∑ _ : Fin n, (1:ℕ) ≤ ∑ i, (f i).visits :=
    Finset.sum_le_sum fun i _ => visits_pos (f i)
  simpa using h

theorem Fits.mono (h : s.Fits b d) (hb : b ≤ b') (hd : d ≤ d') : s.Fits b' d' := by
  induction s generalizing d d' with
  | leaf p => exact show p.length ≤ b' from (show p.length ≤ b from h).trans hb
  | append p q hp hq =>
    rw [Fits] at h ⊢
    exact ⟨h.1.trans_le hd,hp h.2.1 (Nat.sub_le_sub_right hd 1),
      hq h.2.2 (Nat.sub_le_sub_right hd 1)⟩
  | loop n f ih =>
    rw [Fits] at h ⊢
    exact ⟨h.1.trans_le hd,fun i => ih i (h.2 i) (Nat.sub_le_sub_right hd 1)⟩

theorem Fits.length (h : s.Fits b d) : s.emit.length ≤ s.visits*b := by
  induction s generalizing d with
  | leaf p => simpa only [emit_leaf,visits,one_mul] using (show p.length ≤ b from h)
  | append s t hs ht =>
    rw [Fits] at h
    rw [emit_append,List.length_append,visits,Nat.add_mul,Nat.add_mul]
    exact (Nat.add_le_add (hs h.2.1) (ht h.2.2)).trans (Nat.le_add_right _ _)
  | loop n f ih =>
    rw [Fits] at h
    rw [emit_loop,List.length_flatMap,← List.ofFn_eq_map,List.sum_ofFn,visits,
      Nat.add_mul,Finset.sum_mul]
    exact (Finset.sum_le_sum (fun i _ => ih i (h.2 i))).trans (Nat.le_add_right _ _)

namespace Bound

theorem mono (h : s.Bound b d v) (hb : b ≤ b') (hd : d ≤ d') (hv : v ≤ v') :
    s.Bound b' d' v' := ⟨h.fits.mono hb hd,h.nodes.trans hv⟩

theorem length (h : s.Bound b d v) : s.emit.length ≤ v*b :=
  h.fits.length.trans (Nat.mul_le_mul_right _ h.nodes)

theorem cursor (h : (Stream.loop n f).Bound b d v) : n < v :=
  (loop_visits n f).trans_le h.nodes

theorem leaf (hp : p.length ≤ b) : (Stream.leaf p).Bound b 0 1 := ⟨hp,le_rfl⟩

theorem append (hs : s.Bound b d v) (ht : t.Bound b d v') :
    (s.append t).Bound b (d+1) (v+v'+1) :=
  ⟨⟨Nat.succ_pos _,hs.fits,ht.fits⟩,Nat.succ_le_succ (Nat.add_le_add hs.nodes ht.nodes)⟩

theorem loop_sum {v : Fin n → ℕ} (h : ∀ i, (f i).Bound b d (v i)) :
    (Stream.loop n f).Bound b (d+1) ((∑ i, v i)+1) :=
  ⟨⟨Nat.succ_pos _,fun i => (h i).fits⟩,Nat.succ_le_succ (Finset.sum_le_sum fun i _ =>
    (h i).nodes)⟩

theorem loop (h : ∀ i, (f i).Bound b d v) : (Stream.loop n f).Bound b (d+1) (n*v+1) := by
  simpa using loop_sum (v:=fun _ => v) h

theorem «repeat» (h : s.Bound b d v) (n : ℕ) : (s.repeat n).Bound b (d+1) (n*v+1) :=
  loop (fun _ => h)

end Bound
end CoulombDynamics.Uniform.Stream
