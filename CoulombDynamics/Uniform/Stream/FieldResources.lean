module

public import CoulombDynamics.Uniform.Stream.FieldStack

/-!
# Polynomial work and storage for the field structure table

Time charges every entry. The scratch bound permits keeping the complete
current tape as well as its evaluation stack and all register banks. A
new entry may replace the previous one. The optional materialized table
has one bit per triple of coordinates.
-/

@[expose] public section
namespace CoulombDynamics.Uniform.Field.Tape

open Machine Execution Execution.Overhead

def tag : Cmd → Fin 9 × ℕ × ℕ × ℕ
  | .prepare i j m => (0,i,j,m)
  | .bit => (1,0,0,0)
  | .split n => (2,n,0,0)
  | .ll => (3,0,0,0)
  | .ah => (4,0,0,0)
  | .lh => (5,0,0,0)
  | .hl => (6,0,0,0)
  | .merge => (7,0,0,0)
  | .done => (8,0,0,0)

theorem tag_injective : Function.Injective tag := by
  intro c d
  cases c <;> cases d <;> simp [tag]

theorem tag_fits {B : ℕ} {c : Cmd} (h : Legal B c) :
    (tag c).1.val < 2^4 ∧ (tag c).2.1 < 2^(B+1) ∧
    (tag c).2.2.1 < 2^(B+1) ∧ (tag c).2.2.2 < 2^(B+1) := by
  have ht := Nat.lt_two_pow_self (n:=B+1)
  cases c <;> simp only [Legal,tag] at * <;> norm_num <;> omega

def commandCount : Overhead := 3*input^3+2

def budget : Overhead := commandCount *
  (64 + 3*(const (factor double)*input) + const (factor binary) +
    (const (factor square)*input + const (factor parts)) +
    const (factor join) + const (factor extract))

theorem time_eq (B : ℕ) : time B = budget B := rfl

def scratch (B : ℕ) :=
  storage double B + storage square B + storage parts B + storage binary B +
    storage join B + storage extract B

def reserve {R : Type} [Fintype R] (F : R → Expr R) : Overhead :=
  const (2*Fintype.card R + Machine.size F) *
    ((input+1) * const (Machine.size F+1))

def cellWidth {R : Type} [Fintype R] (F : R → Expr R) : Overhead :=
  (input+1) * const (Machine.size F+1)

def slotWidth : Overhead :=
  input+1 + cellWidth parts + cellWidth binary + cellWidth join + cellWidth extract

def fixed : Overhead :=
  reserve double + reserve square + reserve parts + reserve binary + reserve join +
    reserve extract

def tapeWidth : Overhead := 4 + 3*(input+1)

def space : Overhead :=
  commandCount*tapeWidth + (8*commandCount+12)*slotWidth + fixed

variable {B n i j m : ℕ}

theorem run_space (h : 2^n ≤ B) (hi : i ≤ B) (hj : j ≤ B) (hm : m ≤ B) (k : ℕ) :
    let t := generate n i j m
    let s := (t.take k).foldl (runOne B) []
    Fits (slotBits B) s ∧
    t.length * (4+3*(B+1)) + (s.length+12) * slotBits B + scratch B ≤ space B := by
  dsimp only
  have hs := peak h hi hj hm k
  refine ⟨hs.1,Nat.add_le_add (Nat.add_le_add
    (Nat.mul_le_mul_right _ (count h i j m))
    (Nat.mul_le_mul_right _ (Nat.add_le_add_right hs.2 _))) le_rfl⟩

/-- Time to generate the whole table by three coordinate loops. -/
def tableTime : Overhead := input^3 * (budget + 1)

/-- Space even when a complete copy of the table is requested. -/
def tableSpace : Overhead := input^3 + 3*(input+1) + space

def entryTime (n i j m : ℕ) := ((generate n i j m).map price).sum + 1

theorem table_time (h : 2^n ≤ B) :
    (∑ i : Fin B, ∑ j : Fin B, ∑ m : Fin B, entryTime n i.val j.val m.val) ≤ tableTime B := by
  have hb (i j m : Fin B) : entryTime n i.val j.val m.val ≤ time B + 1 :=
    Nat.succ_le_succ (total h i.isLt.le j.isLt.le m.isLt.le)
  refine le_trans (Finset.sum_le_sum fun i _ =>
      Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun m _ => hb i j m) ?_
  change _ ≤ B^3 * (time B + 1)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  exact le_of_eq (by ring)

end CoulombDynamics.Uniform.Field.Tape
