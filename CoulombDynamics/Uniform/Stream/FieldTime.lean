module

public import CoulombDynamics.Uniform.Stream.FieldTape

/-!
# Instruction counts for uniform generation of one mask

The schedule builder prepends each command once. Each nonterminal
level has five children and six local commands. Together these give
a cubic bound on the number of commands in the digit count. Even
charging a full word-length loop for each command remains polynomial.
-/

@[expose] public section
namespace CoulombDynamics.Uniform.Field.Tape

open Machine

def build : ℕ → List Cmd → List Cmd
  | 0, t => .bit :: t
  | n+1, t =>
    .split n :: build n (.ll :: build n (.ah :: build n (.lh :: build n
      (.hl :: build n (.merge :: t)))))

def generate (n i j m : ℕ) := Cmd.prepare i j m :: build n [.done]

theorem build_eq (n : ℕ) (t : List Cmd) : build n t = tape n ++ t := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    simp only [build,tape,ih,List.append_assoc,List.cons_append,List.nil_append]

theorem generate_eq (n i j m : ℕ) : generate n i j m = program n i j m := by
  simp [generate,program,build_eq]

theorem tape_length (n : ℕ) : (tape n).length ≤ 3*(2^n)^3 := by
  induction n with
  | zero => exact show 1 ≤ 3 by decide
  | succ n ih =>
    rw [tape,pow_succ 2 n,mul_pow]
    have : 0 < (2^n:ℕ)^3 := by positivity
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega

def commands (B : ℕ) := 3*B^3+2

theorem count {n B : ℕ} (h : 2^n ≤ B) (i j m : ℕ) :
    (generate n i j m).length ≤ commands B := by
  rw [generate_eq,program]
  have := (tape_length n).trans (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left h 3))
  simp only [commands,List.length_append,List.length_cons,List.length_nil]
  omega

def Legal (B : ℕ) : Cmd → Prop
  | .prepare i j m => i ≤ B ∧ j ≤ B ∧ m ≤ B
  | .split n => n ≤ B
  | _ => True

theorem tape_legal {n B : ℕ} (h : 2^n ≤ B) : ∀ c ∈ tape n, Legal B c := by
  induction n with
  | zero => simp [tape,Legal]
  | succ n ih =>
    rw [pow_succ] at h
    have hn : 2^n ≤ B := by omega
    have hne := (Nat.lt_two_pow_self (n:=n)).le.trans hn
    intro c hc
    simp only [tape,List.mem_append,List.mem_singleton] at hc
    rcases hc with ((((((((((rfl|hc)|rfl)|hc)|rfl)|hc)|rfl)|hc)|rfl)|hc)|rfl) <;>
      first | exact ih hn _ hc | exact hne | trivial

theorem legal {n B i j m : ℕ} (h : 2^n ≤ B) (hi : i ≤ B) (hj : j ≤ B) (hm : m ≤ B) :
    ∀ c ∈ generate n i j m, Legal B c := by
  intro c hc
  rw [generate_eq,program] at hc
  simp only [List.mem_append,List.mem_singleton] at hc
  rcases hc with (rfl|hc)|rfl
  · exact ⟨hi,hj,hm⟩
  · exact tape_legal h _ hc
  trivial

def kernelTime : Cmd → ℕ
  | .prepare i j m => instructions double i + instructions double j + instructions double m
  | .bit => instructions binary 1
  | .split n => instructions square n + instructions parts 1
  | .merge => instructions join 1
  | .done => instructions extract 1
  | _ => 0

/-- Fixed overhead for generating the command and rearranging at most
eight stack items, in addition to the stack-machine kernel cost. -/
def price (c : Cmd) := 64 + kernelTime c

def perCommand (B : ℕ) :=
  64 + 3*(factor double*B) + factor binary + (factor square*B + factor parts) +
    factor join + factor extract

theorem price_le {B : ℕ} {c : Cmd} (h : Legal B c) : price c ≤ perCommand B := by
  have ht {R : Type} [Fintype R] (F : R → Expr R) {k : ℕ} (hk : k ≤ B) :
      instructions F k ≤ factor F * B :=
    (costs F k B).1.trans (Nat.mul_le_mul_left _ hk)
  have ho (F : Reg → Formula) : instructions F 1 ≤ factor F := by
    simpa using (costs F 1 B).1
  have hb := ho binary
  have hp := ho parts
  have hj := ho join
  have he := ho extract
  cases c <;> simp only [Legal,price,kernelTime,perCommand] at h ⊢
  · have := ht double h.1
    have := ht double h.2.1
    have := ht double h.2.2
    omega
  · omega
  · have := ht square h
    omega
  all_goals omega

def time (B : ℕ) := commands B * perCommand B

theorem total {n B i j m : ℕ} (h : 2^n ≤ B) (hi : i ≤ B) (hj : j ≤ B) (hm : m ≤ B) :
    ((generate n i j m).map price).sum ≤ time B := by
  have hl := legal h hi hj hm
  refine le_trans ?_ (Nat.mul_le_mul_right (perCommand B) (count h i j m))
  generalize generate n i j m = l at *
  induction l with
  | nil => simp
  | cons c cs ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm _ (perCommand B)]
    exact Nat.add_le_add (price_le (hl c (by simp))) (ih (fun a ha => hl a (by simp [ha])))

end CoulombDynamics.Uniform.Field.Tape
