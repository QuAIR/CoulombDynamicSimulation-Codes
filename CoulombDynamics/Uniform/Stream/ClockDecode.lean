module

public import CoulombDynamics.Uniform.Stream.ClockAtKey

/-!
# Parsing a pair of signed delay answers

A single register tick clamps both answers and decrements the fine
answer. For a permitted answer the output words already fit their
destination registers. No remainder computation is required.
-/

@[expose] public section
namespace CoulombDynamics.Uniform.Clock

open Model Machine

inductive Port
  | low | high | lowSign | highSign
  deriving Fintype, DecidableEq

def negative (z : ℤ) : ℕ := if z < 0 then 1 else 0

def portInput (x y : ℤ) : Port → ℕ
  | .low => x.natAbs
  | .high => y.natAbs
  | .lowSign => negative x
  | .highSign => negative y

def clamp : Port → Expr Port
  | .low => .select (.get .lowSign) (.lit 0) (.get .low)
  | .high => .select (.get .highSign) (.lit 0) (.binary .sub (.get .high) (.lit 1))
  | _ => .lit 0

def readPair (C L : ℕ) (x y : ℤ) :=
  tick clamp (width clamp (keyBits C L)) (portInput x y)

variable {C L a : ℕ} {x y : ℤ} {P : Parameters} {h : ℝ}

theorem readPair_eq (hx : x.natAbs < 2^keyBits C L) (hy : y.natAbs < 2^keyBits C L) :
    readPair C L x y .low = x.toNat ∧ readPair C L x y .high = y.toNat-1 := by
  have h : ∀ i, portInput x y i ≤ 2^keyBits C L := by
    intro j
    have h := Nat.two_pow_pos (keyBits C L)
    cases j <;> simp [portInput,negative] <;> first | omega | split_ifs <;> omega
  rw [readPair,tick_eq _ h]
  simp only [Machine.step,clamp,Expr.eval,Op.eval,portInput,negative]
  by_cases hx₀ : x < 0 <;> by_cases hy₀ : y < 0 <;> simp [hx₀,hy₀] <;> omega

theorem port_width (C : ℕ) (ha : a ≤ L) :
    clockWidth L (L+7) a+1 ≤ keyBits C L := by
  unfold clockWidth keyBits fine
  omega

theorem readPair_parse (ha : a ≤ L) (hx : x.natAbs < 2^(clockWidth L (L+7) a+1))
    (hy : y.natAbs < 2^keyBits C L) :
    readPair C L x y .low = (parse C L a x y).1.val ∧
    readPair C L x y .high = (parse C L a x y).2.val := by
  have hx' := hx.trans_le (Nat.pow_le_pow_right (by decide) (port_width C ha))
  have he := readPair_eq hx' hy
  simp only [parse,toKey,he.1,he.2,Nat.mod_eq_of_lt
    (show x.toNat < 2^(clockWidth L (L+7) a+1) by omega),
    Nat.mod_eq_of_lt (show y.toNat-1 < 2^keyBits C L by omega),and_self]

theorem readPair_query (C : ℕ) (ha : a ≤ L) (s : ∀ h : ℝ, Supply P h)
    (hh : 0 ≤ h) (hu : h ≤ (2:ℝ)^L) :
    let x := ((s h).time (L+7+a+1)).code
    let y := ((s h).time (fine C L)).code
    let z := query C L a s h
    readPair C L x y .low = z.1.val ∧ readPair C L x y .high = z.2.val ∧
      (∀ i, portInput x y i < 2^keyBits C L) ∧ L+7+a+1 ≤ 2*L+8 ∧
      fine C L = 4*L+C+12 := by
  obtain ⟨_,_,hx,hy⟩ := query_eq C a s hh hu
  obtain ⟨hl,hu'⟩ := readPair_parse ha hx hy
  refine ⟨hl,hu',?_,by omega,by unfold fine; omega⟩
  have hkey : 1 < 2^keyBits C L := Nat.one_lt_two_pow (by unfold keyBits; omega)
  have hx' := hx.trans_le (Nat.pow_le_pow_right (by decide) (port_width C ha))
  intro j
  cases j <;> simp only [portInput,negative] <;> first | omega | split_ifs <;> omega

end CoulombDynamics.Uniform.Clock
