module

public import CoulombDynamics.Uniform.Stream.FieldProduct

/-!
# A straight-line stack schedule for each multiplication mask

The five recursive calls share a stored high-high term. Preparing the
schedule needs only the tower height and three coordinate numbers.
Each command touches a fixed number of entries at the top of the stack.
-/

@[expose] public section
namespace CoulombDynamics.Uniform.Field.Tape

open Partition.Seed Partition.Seed.BinaryField

inductive Cmd
  | prepare (i j m : ℕ)
  | bit
  | split (n : ℕ)
  | ll | ah | lh | hl
  | merge
  | done

def slot (s : List ℕ) (i : ℕ) := s[i]?.getD 0

def runOne (B : ℕ) (s : List ℕ) : Cmd → List ℕ
  | .prepare i j m => basisMask B i :: basisMask B j :: basisMask B m :: s
  | .bit => exec binary B (two (slot s 0) (slot s 1)) .a :: s.drop 2
  | .split n =>
    let p := exec parts B (bank (slot s 0) (slot s 1) 0 0 0 (scale B n))
    [p .b,p .d,p .a,p .b,p .c,p .d,p .e,p .q] ++ s.drop 2
  | .ll => (slot s 1) :: (slot s 3) :: s
  | .ah => (slot s 6) :: (slot s 1) :: s
  | .lh => [(slot s 3),(slot s 6),(slot s 0),(slot s 1),(slot s 2),(slot s 4),(slot s 5)] ++ s.drop 8
  | .hl => (slot s 4) :: (slot s 5) :: s
  | .merge => exec join B (bank (slot s 3) (slot s 2) (slot s 1) (slot s 0) (slot s 4) (slot s 7)) .a :: s.drop 8
  | .done => exec extract B (two (slot s 0) (slot s 1)) .a :: s.drop 2

def tape : ℕ → List Cmd
  | 0 => [.bit]
  | n+1 =>
    let t := tape n
    [.split n] ++ t ++ [.ll] ++ t ++ [.ah] ++ t ++ [.lh] ++ t ++ [.hl] ++ t ++ [.merge]

def program (n i j m : ℕ) := [.prepare i j m] ++ tape n ++ [.done]

theorem keep_scale (B x y q : ℕ) (hq : q ≤ 2^B) :
    exec parts B (bank x y 0 0 0 q) .q = q := by
  rw [exec,Machine.tick,Machine.Expr.execute]
  change q % 2^Machine.width parts B = _
  refine Nat.mod_eq_of_lt (hq.trans_lt (Nat.pow_lt_pow_right (by decide) ?_))
  exact (Nat.lt_succ_self _).trans_le (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))

theorem product_stack {n B : ℕ} (h : 2^n ≤ B) (x y : ℕ) (s : List ℕ) :
    (tape n).foldl (runOne B) (x::y::s) = product B n x y :: s := by
  induction n generalizing x y s with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ] at h
    have hn : 2^n ≤ B := by omega
    have hq : scale B n ≤ 2^B := by rw [scale_eq hn]; exact Nat.pow_le_pow_right (by decide) hn
    simp only [tape,List.foldl_append,List.foldl_cons,List.foldl_nil,runOne,
      List.drop_succ_cons,List.drop_zero,List.cons_append,List.nil_append,
      slot,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,ih hn,keep_scale _ _ _ _ hq]
    rfl

theorem execute {n B : ℕ} (h : 2^n ≤ B) (i j m : ℕ) :
    (program n i j m).foldl (runOne B) [] = [maskValue B n i j m] := by
  simp only [program,List.foldl_append,List.foldl_cons,List.foldl_nil,runOne,product_stack h]
  rfl

theorem execute_entry {n B : ℕ} (h : (tower n).digits ≤ B) (i j m : Fin (tower n).digits) :
    (program n i.val j.val m.val).foldl (runOne B) [] = [((tower n).entry i j m).val] := by
  rw [execute (by rwa [← tower_digits n]),maskValue_eq h]

end CoulombDynamics.Uniform.Field.Tape
