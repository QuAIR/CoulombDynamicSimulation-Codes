module

public import CoulombDynamics.Uniform.Stream.ClockLedger

/-!
# Constant-space access to irregular and regularly spaced outputs

For an irregular schedule the delayed laboratory computation is requested
once per element, while folding over the input. For a regular schedule the
same stream is used at every call. Its two times can be reconstructed
directly from the index and the one input delay word.
-/

@[expose] public section
namespace CoulombDynamics.Uniform.Clock

open Execution

variable {W β : Type} {L a K : ℕ}

namespace Reader

variable (D : Reader W)

/-- A fused left fold. The source need only expose its current item. -/
def scan (F : Body W) (receive : β → Event W → β) (u : β)
    (items : List (Item (L+7) a)) :=
  (items.foldl (fun x v => D.consume receive x (request F v)) (0,u)).2

theorem scan_eq (F : Body W) (receive : β → Event W → β) (u : β)
    (items : List (Item (L+7) a)) :
    D.scan F receive u items = (D.journal 0 (requests F items)).foldl receive u := by
  rw [← D.send_eq,send,requests,List.foldl_map]
  rfl

def atIndex (q : Request W) (i : ℕ) :=
  delimit (D.render (regular D.L D.b D.a i q.1) q.2)

def indexed (q : Request W) (receive : β → Event W → β) (s : ℕ × β) :=
  (s.1+1,(batch D.cap D.rate (D.atIndex q s.1) receive s.2).1)

theorem indexed_eq (q : Request W) (receive : β → Event W → β) (u : β)
    (v : Item D.b D.a) (hv : q.1 = word v) (hK : K ≤ 2^D.a) (hT : K*v.delay ≤ 2^D.L) :
    (D.indexed q receive)^[K] (0,u) = (K,D.send receive u (List.replicate K q)) ∧
      D.carry 0 (List.replicate K q) = K*q.1 := by
  induction K with
  | zero => simp [send,carry]
  | succ K ih =>
    have hh := v.positive
    rw [Nat.cast_succ,add_mul,one_mul] at hT
    have hh' : K*v.delay ≤ 2^D.L := by linarith
    have hx := (repeated v.sample hh.le K).bound hh' (by omega : K ≤ 2^D.a)
    have hy : q.1 ≤ 2^clockWidth D.L D.b D.a := by
      rw [hv]
      exact (input v.sample hh.le).bound (by nlinarith : v.delay ≤ 2^D.L)
        (Nat.two_pow_pos D.a)
    have hx' : K*q.1 ≤ 2^clockWidth D.L D.b D.a := by rw [hv]; exact hx
    obtain ⟨hi,hc⟩ := ih (by omega) hh'
    have hq : D.atIndex q K = D.row (K*q.1) q := by
      rw [atIndex,regular_eq (by omega : K ≤ 2^D.a) hy]
      rfl
    rw [Function.iterate_succ_apply',hi,List.replicate_succ']
    constructor
    · rw [D.resume,hc]
      simp only [List.foldl_cons,List.foldl_nil,indexed,hq]
      rfl
    · rw [carry,List.foldl_append,List.foldl_cons,List.foldl_nil]
      change run D.L D.b D.a (D.carry 0 (List.replicate K q)) q.1 .prev = _
      rw [hc,(run_eq hx' hy).1,Nat.succ_mul]

theorem atIndex_eq (q : Request W) (v : Item D.b D.a) (hv : q.1 = word v)
    (hK : K ≤ 2^D.a) (hT : K*v.delay ≤ 2^D.L) (i : Fin K) :
    D.atIndex q i.val = D.row (D.carry 0 (List.replicate i.val q)) q := by
  have hh := v.positive
  have h := i.isLt.le.trans hK
  have ht := (mul_le_mul_of_nonneg_right (by exact_mod_cast i.isLt.le : (i.val:ℝ) ≤ K)
    hh.le).trans hT
  have hy : q.1 ≤ 2^clockWidth D.L D.b D.a := by
    rw [hv]
    exact (input v.sample hh.le).bound (le_trans (le_mul_of_one_le_left hh.le
      (by exact_mod_cast (Nat.zero_le i.val).trans_lt i.isLt : (1:ℝ) ≤ K)) hT)
      (Nat.two_pow_pos D.a)
  rw [(D.indexed_eq q (fun _ _ => ()) () v hv h ht).2,atIndex,regular_eq h hy]
  rfl

end Reader
end CoulombDynamics.Uniform.Clock
