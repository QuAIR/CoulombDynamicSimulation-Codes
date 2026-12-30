module

public import CoulombDynamics.Uniform.Stream.Dispatch

/-!
# Tail-recursive streaming to a user-supplied consumer

For any consumer and any initial consumer state, feeding it from the
cursor gives the same result as a left fold over the mathematical list.
The implementation halts immediately on the empty cursor, regardless of
unused fuel. The proof bounds the cursor after every prefix of the run.
-/

@[expose] public section
namespace CoulombDynamics.Uniform.Stream.Cursor

variable {α β : Type} {B b d k : ℕ} {s : Stream α}
  {x y : List ℕ} {p : List α} (consume : β → α → β)

def push (consume : β → α → β) (u : β) : Option α → β
  | none => u
  | some a => consume u a

def drive (B : ℕ) (s : Stream α) (consume : β → α → β) : ℕ → ℕ → β → β × ℕ
  | 0, z, u => (u,z)
  | j+1, z, u =>
    if z = 0 then (u,0)
    else
      let a := dispatch B s z
      drive B s consume j a.bank (push consume u a.out)

theorem idle (B : ℕ) (s : Stream α) (j : ℕ) (u : β) :
    drive B s consume j 0 u = (u,0) := by
  cases j <;> simp [drive]

theorem progress (hx : x ≠ []) (h : Safe b d x) (hb : b+1 < B)
    {o : Option α} (he : step s x = (o,y)) (j : ℕ) (u : β) :
    drive B s consume (j+1) (pack B x) u =
      drive B s consume j (pack B y) (push consume u o) := by
  have ha := agrees s h.2 hb
  rw [he] at ha
  rw [drive,ite_eq_right (pack_nonzero hx)]
  simp only [ha.1,ha.2]

namespace Journey

theorem exact_run (h : Journey s b d x y k p) (hb : b+1 < B) (u : β) :
    drive B s consume k (pack B x) u = (p.foldl consume u,pack B y) := by
  induction h generalizing u with
  | stop => rfl
  | @move x o y z k p hx hs he _ ih =>
    rw [progress consume hx hs hb he,ih,List.foldl_append]
    cases o <;> rfl

theorem run (h : Journey s b d x y k p) (hy : y = []) (hb : b+1 < B) {j : ℕ}
    (hj : k ≤ j) (u : β) :
    drive B s consume j (pack B x) u = (p.foldl consume u,0) := by
  induction h generalizing j u with
  | stop => rw [hy,pack,idle,List.foldl_nil]
  | @move x o y z k p hx hs he _ ih =>
    cases j with
    | zero => omega
    | succ j =>
      rw [progress consume hx hs hb he,ih hy (by omega),List.foldl_append]
      cases o <;> rfl

theorem active (h : Journey s b d x y k p) (hb : b+1 < B) {j : ℕ} (hj : j < k) (u : β) :
    (drive B s consume j (pack B x) u).2 ≠ 0 := by
  induction h generalizing j u with
  | stop => omega
  | move hx hs he _ ih =>
    cases j with
    | zero => exact pack_nonzero hx
    | succ j =>
      rw [progress consume hx hs hb he]
      exact ih (by omega) _

theorem bank (h : Journey s b d x y k p) (hy : y = []) (hb : b+1 < B)
    (j : ℕ) (u : β) : (drive B s consume j (pack B x) u).2 < B^d := by
  induction h generalizing j u with
  | stop =>
    rw [hy,pack,idle]
    exact pow_pos (by omega) _
  | move hx hs he _ ih =>
    cases j with
    | zero => exact pack_lt hs hb
    | succ j =>
      rw [progress consume hx hs hb he]
      exact ih hy _ _

end Journey
end CoulombDynamics.Uniform.Stream.Cursor
