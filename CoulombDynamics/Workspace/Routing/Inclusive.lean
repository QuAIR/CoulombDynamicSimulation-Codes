module

public import CoulombDynamics.Workspace.Routing.Layers

/-!
# Inclusive parallel prefix recurrence

A window ending at row i clips to the beginning of the array. Combining
adjacent windows doubles their length. No identity element is needed,
so a segmented associative operation can be used directly.
-/

@[expose] public section
noncomputable section

namespace CoulombDynamics.Workspace.Routing

variable {A : Type*} {n : ℕ} (f : A → A → A)

def prev (i : Fin n) (r : ℕ) : Fin n := ⟨i.val-r,by omega⟩

def window (x : Fin n → A) (i : Fin n) : ℕ → A
  | 0 => x i
  | r+1 => if r < i.val then f (x (prev i (r+1))) (window x i r) else window x i r

@[simp] theorem window_zero (x : Fin n → A) (i : Fin n) : window f x i 0 = x i := rfl

theorem window_step (x : Fin n → A) (i : Fin n) (r : ℕ) :
    window f x i (r+1) = if r < i.val then f (x (prev i (r+1))) (window f x i r)
      else window f x i r := rfl

def inclusive (x : Fin n → A) : Fin n → A := fun i => window f x i i.val

theorem window_sat (x : Fin n → A) (i : Fin n) {r : ℕ} (h : i.val ≤ r) :
    window f x i r = inclusive f x i := by
  induction r with
  | zero => unfold inclusive; rw [Nat.eq_zero_of_le_zero h]
  | succ r ih =>
    by_cases hr : r < i.val
    · unfold inclusive; rw [show i.val = r+1 by omega]
    rw [window,ite_eq_right hr,ih (le_of_not_gt hr)]

variable {f}

theorem window_merge (hf : ∀ a b c, f (f a b) c = f a (f b c)) (x : Fin n → A) (i : Fin n) {v : ℕ}
    (hv : v < i.val) (u : ℕ) :
    window f x i (v+1+u) =
      f (window f x (prev i (v+1)) u) (window f x i v) := by
  induction u with
  | zero => rw [Nat.add_zero,window_step,ite_eq_left hv,window_zero]
  | succ u ih =>
    have he : v+1+u < i.val ↔ u < (prev i (v+1)).val := by simp only [prev]; omega
    have hp : prev i (v+1+u+1) = prev (prev i (v+1)) (u+1) := by
      apply Fin.ext
      simp only [prev]
      omega
    rw [← Nat.add_assoc,window_step,window_step f x (prev i (v+1)) u,ih]
    simp only [he,hp]
    split
    · exact (hf _ _ _).symm
    rfl

theorem inclusive_succ (hf : ∀ a b c, f (f a b) c = f a (f b c)) (x : Fin (n+1) → A) (i : Fin n) :
    inclusive f x i.succ = f (inclusive f x i.castSucc) (x i.succ) := by
  have hm := window_merge hf x i.succ (v:=0) (by simp) i.val
  rw [show prev i.succ (0+1) = i.castSucc by ext; simp [prev],window_zero,
    show 0+1+i.val=i.succ.val by simp; omega] at hm
  exact hm

@[simp] theorem inclusive_zero (f : A → A → A) (x : Fin (n+1) → A) :
    inclusive f x 0 = x 0 := rfl

def advance (f : A → A → A) (r : ℕ) (x : Fin n → A) (i : Fin n) :=
  if r ≤ i.val then f (x (prev i r)) (x i) else x i

theorem double_window (hf : ∀ a b c, f (f a b) c = f a (f b c)) (x : Fin n → A) {r : ℕ} (hr : 0 < r) :
    advance f r (fun i => window f x i (r-1)) = fun i => window f x i (2*r-1) := by
  funext i
  unfold advance
  split
  next h =>
    have hm := window_merge hf x i (v:=r-1) (by omega) (r-1)
    rw [show r-1+1=r by omega,show r+(r-1)=2*r-1 by omega] at hm
    exact hm.symm
  next h => dsimp only; rw [window_sat f x i (r:=r-1) (by omega),window_sat f x i (r:=2*r-1) (by omega)]

def scanList (f : A → A → A) : List ℕ → (Fin n → A) → Fin n → A
  | [],x => x
  | r :: l,x => scanList f l (advance f r x)

theorem scanList_append (f : A → A → A) (l r : List ℕ) (x : Fin n → A) :
    scanList f (l++r) x = scanList f r (scanList f l x) := by
  induction l generalizing x <;> simp_all [scanList]

def steps (k : ℕ) := (List.range k).map fun j => 2^j

@[simp] theorem steps_length (k : ℕ) : (steps k).length = k := by simp [steps]

theorem scan_window (hf : ∀ a b c, f (f a b) c = f a (f b c)) (x : Fin n → A) (k : ℕ) :
    scanList f (steps k) x = fun i => window f x i (2^k-1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hs : steps (k+1) = steps k ++ [2^k] := by simp [steps,List.range_succ]
    rw [hs,scanList_append,ih,pow_succ',scanList,scanList]
    exact double_window hf x (by positivity)

theorem scan_inclusive (hf : ∀ a b c, f (f a b) c = f a (f b c)) (x : Fin n → A) {k : ℕ} (hn : n ≤ 2^k) :
    scanList f (steps k) x = inclusive f x := by
  rw [scan_window hf]
  exact funext fun i => window_sat f x i (by omega)

end CoulombDynamics.Workspace.Routing
