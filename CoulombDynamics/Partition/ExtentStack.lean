module

public import CoulombDynamics.Partition.WidthTable
public import CoulombDynamics.Uniform.MachineCost

/-!
# Register-machine implementation of the extent table

Each layer consumes the preceding vector in one synchronous register
update. An addition instruction contains two register numbers, the
constant two and one local size. All arithmetic is over natural numbers.
-/

@[expose] public section

namespace CoulombDynamics.Partition.WidthCache

open CoulombDynamics.Uniform.Machine

variable {Q S d warm D A B : ℕ} {fee : Fee}

def LocalBound (fee : Fee) (S A : ℕ) : Prop :=
  ∀ w x, 0 < x → x ≤ S → fee w x ≤ A

def expression (fee : Fee) : Request D → Expr (Index D)
  | .zero => .lit 0
  | .add w x p q =>
    .binary .add (.binary .add (.lit (fee w x)) (.binary .mul (.lit 2) (.get p))) (.get q)

def block (fee : Fee) (l : Layer D) (j : Index D) : Expr (Index D) := expression fee l[j.val]

def registers (old : Sheet D) (j : Index D) := old[j.val]

def clock (fee : Fee) (B : ℕ) (old : Sheet D) (l : Layer D) : Sheet D :=
  let F := block fee l
  Vector.ofFn (tick F (CoulombDynamics.Uniform.Machine.width F B) (registers old))

def evaluate (fee : Fee) (B Q S D d warm : ℕ) : Sheet D :=
  (script Q S D d warm).foldl (clock fee B) (Vector.replicate (capacity D) 0)

def answer (fee : Fee) (B Q S d warm : ℕ) : ℕ :=
  read (evaluate fee B Q S d d warm) (location Q S d 0 0 S)

theorem eval_expression (old : Sheet D) (r : Request D) :
    (expression fee r).eval (registers old) = execute fee old r := by
  cases r <;> rfl

theorem clock_eq {old : Sheet D} (h : ∀ i, registers old i ≤ 2^B) (l : Layer D) :
    clock fee B old l = update fee old l := by
  ext i
  simp only [clock,update,tick_eq (block fee l) h,Vector.getElem_ofFn,step,block,eval_expression]

theorem run_bound (hs : 0 < S) (ha : LocalBound fee S A)
    (Q D d warm : ℕ) (j : Index D) :
    registers (run fee Q S D d warm) j ≤ A * 4^d := by
  induction d generalizing warm j with
  | zero => simp [run,script,registers]
  | succ d ih =>
    let u := (number D).symm j
    have hb := width_bounds Q hs u
    have hx := ha warm _ hb.1 hb.2
    have ht : A ≤ A*4^d := Nat.le_mul_of_pos_right _ (by positivity)
    have hr : ∀ r : Sheet D, registers r j = read r u := by
      intro r
      simp [registers,read,u]
    rw [hr,read_succ,request]
    dsimp only
    split
    · exact Nat.zero_le _
    rename_i hh
    generalize number D (location _ _ _ _ _ _) = p
    generalize number D (location _ _ _ _ _ _) = q
    change fee warm (width Q S u) + 2*registers (run fee Q S D d (warm-1)) p +
      registers (run fee Q S D d (warm-1)) q ≤ A*4^(d+1)
    have hp := ih (warm-1) p
    have hq := ih (warm-1) q
    rw [pow_succ,← Nat.mul_assoc]
    omega

theorem evaluate_eq (hs : 0 < S) (ha : LocalBound fee S A)
    (hb : A * 4^d ≤ 2^B) (Q D warm : ℕ) :
    evaluate fee B Q S D d warm = run fee Q S D d warm := by
  induction d generalizing warm with
  | zero => rfl
  | succ d ih =>
    have ht : A * 4^d ≤ 2^B :=
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 4) (Nat.le_succ d))).trans hb
    rw [evaluate,script,List.foldl_append,List.foldl_cons,List.foldl_nil]
    change clock fee B (evaluate fee B Q S D d (warm-1)) _ = _
    rw [ih ht,clock_eq (fun i => (run_bound hs ha Q D d (warm-1) i).trans ht)]
    conv_rhs =>
      rw [run,script,List.foldl_append,List.foldl_cons,List.foldl_nil]
    rfl

theorem answer_eq (hs : 0 < S) (ha : LocalBound fee S A) (hb : A * 4^d ≤ 2^B)
    (hQ : 128 ≤ Q) (warm : ℕ) :
    answer fee B Q S d warm = recursive fee Q d warm S := by
  rw [answer,evaluate_eq hs ha hb]
  exact cached_eq fee hQ hs d warm

end CoulombDynamics.Partition.WidthCache
