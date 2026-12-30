module

public import CoulombDynamics.Uniform.Stream.ClockStep

/-!
# Sequential delay input and the regular special case

Each item has a clock sample and an independent integer for selecting
the laboratory routine. The duration is proof data. The machine carries one
integer from one item to the next. Theorems apply at every cut, with
no rescanning of any previous delay.
-/

@[expose] public section
namespace CoulombDynamics.Uniform.Clock

open Model CoulombDynamics.Frame

structure Item (b a : ℕ) where
  delay : ℝ
  positive : 0 < delay
  sample : DyadicSample (b+a+1) delay
  selector : ℤ

variable {b a L k x K : ℕ} {t h : ℝ}

def word (v : Item b a) := v.sample.code.toNat

def elapsed (l : List (Item b a)) := (l.map Item.delay).sum

def step (L b a x y : ℕ) := run L b a x y .prev

def current (L : ℕ) (l : List (Item b a)) :=
  (l.map word).foldl (step L b a) 0

theorem elapsed_nonneg (l : List (Item b a)) : 0 ≤ elapsed l := by
  apply List.sum_nonneg
  intro y hy
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp hy
  exact v.positive.le

theorem prefix_valid (l : List (Item b a)) (u : Acc (b+a+1) t k x)
    (ht : t + elapsed l ≤ 2^L) (hk : k+l.length ≤ 2^a) :
    Acc (b+a+1) (t+elapsed l) (k+l.length) ((l.map word).foldl (step L b a) x) := by
  induction l generalizing k t x with
  | nil => simpa [elapsed] using u
  | cons v l ih =>
    have he : t+elapsed (v::l) = (t+v.delay)+elapsed l := by simp [elapsed,add_assoc]
    rw [he,List.length_cons,show k+(l.length+1)=k+1+l.length by omega]
    rw [he] at ht
    rw [List.length_cons] at hk
    have h := advance u (by linarith [elapsed_nonneg l] : t+v.delay ≤ 2^L)
      v.sample v.positive.le (by omega)
    exact ih h.acc ht (by omega)

theorem current_valid (l : List (Item b a)) (ht : elapsed l ≤ 2^L) (hk : l.length ≤ 2^a) :
    Acc (b+a+1) (elapsed l) l.length (current L l) := by
  simpa only [zero_add,current] using prefix_valid l (start (b+a+1))
    (L:=L) (by simpa using ht) (by simpa using hk)

theorem current_snoc (L : ℕ) (l : List (Item b a)) (v : Item b a) :
    current L (l++[v]) = run L b a (current L l) (word v) .prev := by
  simp [current,step]

theorem at_cut (l u : List (Item b a)) (v : Item b a)
    (ht : elapsed (l++v::u) ≤ 2^L) (hk : (l++v::u).length ≤ 2^a) :
    let z := run L b a (current L l) (word v)
    Outputs b a l.length (elapsed l) v.delay z ∧
      current L l ≤ 2^clockWidth L b a ∧
      z .prev = current L (l++[v]) ∧ z .prev ≤ 2^clockWidth L b a := by
  have he : elapsed (l++v::u) = elapsed l + v.delay + elapsed u := by simp [elapsed,add_assoc]
  rw [he] at ht
  rw [List.length_append,List.length_cons] at hk
  have ht' : elapsed l + v.delay ≤ 2^L := by linarith [elapsed_nonneg u]
  have ht'' : elapsed l ≤ 2^L := by linarith [v.positive]
  have hc := current_valid l ht'' (by omega)
  have ho := advance hc ht' v.sample v.positive.le (by omega)
  exact ⟨ho,hc.bound ht'' (by omega),(current_snoc _ _ _).symm,ho.acc.bound ht' (by omega)⟩

theorem repeat_cut (v : DyadicSample (b+a+1) h) (hh : 0 < h) (i : Fin K)
    (ht : K*h ≤ 2^L) (hk : K ≤ 2^a) :
    Outputs b a i.val (i.val*h) h (regular L b a i.val v.code.toNat) := by
  refine random_access v hh.le (i.isLt.trans_le hk) (le_trans ?_ ht)
  rw [← add_one_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast i.isLt) hh.le

theorem clock_cost (K L b a : ℕ) :
    K*time ≤ K*fixed ∧ space (clockWidth L b a) ≤ fixed*(L+b+a+3) := by
  refine ⟨Nat.mul_le_mul_left _ (costs 0).1,(costs _).2.trans_eq ?_⟩
  congr 1
  unfold clockWidth
  omega

end CoulombDynamics.Uniform.Clock
