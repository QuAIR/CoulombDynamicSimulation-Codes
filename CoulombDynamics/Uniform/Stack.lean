module

public import CoulombDynamics.Uniform.Limited

/-!
# Exact instruction streams for bounded arithmetic
-/

@[expose] public section
namespace CoulombDynamics.Uniform.Machine

open Execution

variable {R : Type}

/-- A read-only register bank and one evaluation stack. Intermediate
results are words modulo the same power of two as registers. -/
inductive Instr (R : Type)
  | get (i : R)
  | lit (n : ℕ)
  | binary (op : Op)
  | select

def Instr.act (x : R → ℕ) (B : ℕ) (s : List ℕ) : Instr R → List ℕ
  | .get i => (x i % 2^B) :: s
  | .lit n => (n % 2^B) :: s
  | .binary op =>
    match s with
    | y :: z :: t => (op.eval z y % 2^B) :: t
    | _ => []
  | .select =>
    match s with
    | no :: yes :: b :: t => (if b = 0 then no else yes) :: t
    | _ => []

def stack (x : R → ℕ) (B : ℕ) (s : List ℕ) (l : List (Instr R)) :=
  l.foldl (Instr.act x B) s

def Expr.emit : Expr R → List (Instr R)
  | .get i => [.get i]
  | .lit n => [.lit n]
  | .binary op p q => p.emit ++ q.emit ++ [.binary op]
  | .select t p q => t.emit ++ p.emit ++ q.emit ++ [.select]

theorem Expr.emit_length (e : Expr R) : e.emit.length ≤ e.size := by
  induction e <;> simp only [emit,size,List.length_append,List.length_cons,List.length_nil] <;> omega

theorem Expr.execute (e : Expr R) (x : R → ℕ) (B : ℕ) (s : List ℕ) :
    stack x B s e.emit = e.limited x B :: s := by
  unfold stack
  induction e generalizing s with
  | get | lit => rfl
  | binary op u v hu hv =>
    simp only [emit,List.foldl_append,hu,hv,List.foldl_cons,List.foldl_nil,Instr.act,limited]
  | select t u v ht hu hv =>
    simp only [emit,List.foldl_append,ht,hu,hv,List.foldl_cons,List.foldl_nil,Instr.act,limited]

def Fits (B : ℕ) (s : List ℕ) := ∀ i ∈ s, i < 2^B

theorem Instr.fits (i : Instr R) (x : R → ℕ) (B : ℕ) (s : List ℕ) (hs : Fits B s) :
    Fits B (i.act x B s) ∧ (i.act x B s).length ≤ s.length+1 := by
  have hm (a : ℕ) := Nat.mod_lt a (by positivity : 0 < 2^B)
  unfold Fits at *
  cases i with
  | get | lit => simp [Instr.act, hm]; exact hs
  | binary op =>
    rcases s with _|⟨a,_|⟨b,s⟩⟩ <;> simp_all [Instr.act]
  | select =>
    rcases s with _|⟨a,_|⟨b,_|⟨d,s⟩⟩⟩ <;> simp_all [Instr.act]
    split <;> simp_all

theorem stack_fits (x : R → ℕ) (B : ℕ) (s : List ℕ) (hs : Fits B s)
    (l : List (Instr R)) :
    Fits B (stack x B s l) ∧ (stack x B s l).length ≤ s.length + l.length := by
  induction l generalizing s with
  | nil => exact ⟨hs,le_rfl⟩
  | cons i l ih =>
    obtain ⟨h,h'⟩ := i.fits x B s hs
    have he := ih _ h
    change Fits _ (stack x B (i.act x B s) l) ∧ (stack x B (i.act x B s) l).length ≤ _
    rw [List.length_cons]
    exact ⟨he.1,he.2.trans (by omega)⟩

theorem Expr.peak (e : Expr R) (x : R → ℕ) (B j : ℕ) :
    let s := stack x B [] (e.emit.take j)
    Fits B s ∧ s.length ≤ e.size := by
  obtain ⟨h,h'⟩ := stack_fits x B [] (by simp [Fits]) (e.emit.take j)
  simp only [List.length_nil,Nat.zero_add,List.length_take] at h'
  exact ⟨h,h'.trans ((min_le_right _ _).trans e.emit_length)⟩

end CoulombDynamics.Uniform.Machine
