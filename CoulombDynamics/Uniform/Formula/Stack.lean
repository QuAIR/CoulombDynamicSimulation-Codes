module

public import CoulombDynamics.Uniform.Formula

/-!
# A finite postorder interpreter for rational rotation descriptions
-/

@[expose] public section
namespace CoulombDynamics.Uniform.Formula

open Model

inductive Action where
  | push (a : ℤ)
  | neg | abs | inv | add | mul
  deriving DecidableEq

def step (s : List Fraction) (i : Action) : List Fraction :=
  match i,s with
  | .push n,t => Fraction.literal n :: t
  | .neg,x::t => x.negative :: t
  | .abs,x::t => x.magnitude :: t
  | .inv,x::t => x.reciprocal :: t
  | .add,y::x::t => x.plus y :: t
  | .mul,y::x::t => x.times y :: t
  | _,_ => []

def emit : Formula → List Action
  | .int n => [.push n]
  | .neg x => x.emit ++ [.neg]
  | .abs x => x.emit ++ [.abs]
  | .inv x => x.emit ++ [.inv]
  | .add x y => x.emit ++ y.emit ++ [.add]
  | .mul x y => x.emit ++ y.emit ++ [.mul]

theorem length_emit (u : Formula) : u.emit.length ≤ u.cost := by
  induction u <;> simp only [emit,cost,List.length_append,List.length_cons,List.length_nil] <;> omega

theorem evaluate (u : Formula) (s : List Fraction) :
    u.emit.foldl step s = u.eval::s := by
  induction u generalizing s <;>
    simp_all only [emit,List.foldl_append,List.foldl_cons,List.foldl_nil,step,eval]

def small (B : ℕ) (s : List Fraction) := ∀ x ∈ s, Fraction.Fits B x

def Safe (B : ℕ) (s : List Fraction) (p : List Action) :=
  ∀ j, small B ((p.take j).foldl step s)

variable {B : ℕ} {s : List Fraction} {p q : List Action}

theorem Safe.append (hp : Safe B s p) (hq : Safe B (p.foldl step s) q) :
    Safe B s (p++q) := by
  intro j
  rw [List.take_append]
  by_cases h : j ≤ p.length
  · rw [Nat.sub_eq_zero_of_le h,List.take_zero,List.append_nil]
    exact hp _
  rw [List.take_of_length_le (by omega : p.length ≤ j),List.foldl_append]
  exact hq _

theorem Safe.single {a : Action} (h : small B s) (h' : small B (step s a)) :
    Safe B s [a] := by
  intro j
  cases j with
  | zero => exact h
  | succ j => simpa using h'

theorem small.cons {x : Fraction} (h : small B s) (hx : Fraction.Fits B x) :
    small B (x::s) := by
  intro y hy
  rcases List.mem_cons.mp hy with rfl|hy
  · exact hx
  exact h _ hy

theorem safe (x : Formula) (hs : small B s) (hx : x.cost ≤ B) : Safe B s x.emit := by
  have ht := hs.cons (x.fits.mono hx)
  induction x generalizing s with
  | int n => exact Safe.single hs ht
  | neg x ih | abs x ih | inv x ih =>
    rw [cost] at hx
    rw [emit]
    apply (ih hs (by omega) (hs.cons (x.fits.mono (by omega)))).append
    rw [evaluate]
    exact Safe.single (hs.cons (x.fits.mono (by omega))) ht
  | add x y ih jh | mul x y ih jh =>
    rw [cost] at hx
    rw [emit,List.append_assoc]
    apply (ih hs (by omega) (hs.cons (x.fits.mono (by omega)))).append
    rw [evaluate]
    have hu := hs.cons (x.fits.mono (by omega))
    apply (jh hu (by omega) (hu.cons (y.fits.mono (by omega)))).append
    rw [evaluate]
    exact Safe.single (hu.cons (y.fits.mono (by omega))) ht

theorem step_length (s : List Fraction) (a : Action) : (step s a).length ≤ s.length+1 := by
  cases a <;> rcases s with _|⟨x,_|⟨y,s⟩⟩ <;> simp [step]

theorem stack_length (s : List Fraction) (p : List Action) :
    (p.foldl step s).length ≤ s.length + p.length := by
  induction p generalizing s with
  | nil => simp
  | cons a p ih =>
    simp only [List.foldl_cons,List.length_cons]
    exact (ih _).trans (by have := step_length s a; omega)

theorem run (x : Formula) :
    x.emit.foldl step [] = [x.eval] ∧ x.emit.length ≤ x.cost ∧
    ∀ j, let t := (x.emit.take j).foldl step []
         small x.cost t ∧ t.length ≤ x.cost := by
  refine ⟨evaluate _ _,length_emit _,fun j => ⟨x.safe (by simp [small]) le_rfl j,?_⟩⟩
  apply (stack_length [] (x.emit.take j)).trans
  rw [List.length_nil,zero_add,List.length_take]
  exact (min_le_right _ _).trans x.length_emit

end CoulombDynamics.Uniform.Formula
