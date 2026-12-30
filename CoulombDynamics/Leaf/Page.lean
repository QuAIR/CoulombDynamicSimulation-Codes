module

public import CoulombDynamics.Leaf.Cell

/-!
# Storage and access costs of instruction pages

Each transmitted row begins with its length. Decoding a page can
read its cells in their stored order. Empty rows and empty pages
are allowed.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf.Expr.Page

open Matrix
open scoped Matrix.Norms.L2Operator

variable {m n k j h : ℕ}

def Fits (p : Page m) (n k : ℕ) : Prop :=
  ∀ r ∈ p.rows, r.length ≤ k ∧ ∀ z ∈ r, z.Fits (n+k)

theorem fits_emit (s : Sheet n m k) : Fits s.emit n k := s.bounded

theorem Fits.mono {p : Page m} (f : p.Fits n k) (hn : n ≤ j) (hk : k ≤ h) :
    p.Fits j h := by
  intro r hr
  obtain ⟨hl,hz⟩ := f r hr
  exact ⟨hl.trans hk,fun z hz' => (hz z hz').trans_le
    (Nat.pow_le_pow_right (by decide) (Nat.add_le_add hn hk))⟩

theorem header {p : Page m} (f : p.Fits n k) {r : List Cell} (hr : r ∈ p.rows) :
    r.length < 2^(n+k) :=
  (f r hr).1.trans_lt (Nat.lt_two_pow_self.trans_le
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_left k n)))

def words (p : Page m) := (p.rows.map (fun r => r.length+1)).sum

def space (p : Page m) (n k : ℕ) := p.words*(4+n+k)

def spaceBound (n m k : ℕ) := m*(k+1)*(4+n+k)

theorem words_le {p : Page m} (f : p.Fits n k) : p.words ≤ m*(k+1) := by
  suffices ∀ xs : List (List Cell), (∀ r ∈ xs, r.length ≤ k) →
      (xs.map (fun r => r.length+1)).sum ≤ xs.length*(k+1) from
    (this p.rows (fun r hr => (f r hr).1)).trans_eq (by rw [p.count])
  intro xs
  induction xs with
  | nil => simp
  | cons r rs ih =>
    intro he
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,add_comm (_*_) _]
    exact Nat.add_le_add (Nat.succ_le_succ (he r (List.mem_cons_self))) (ih
      (fun x hx => he x (List.mem_cons_of_mem r hx)))

theorem space_le {p : Page m} (f : p.Fits n k) : p.space n k ≤ spaceBound n m k :=
  Nat.mul_le_mul_right _ (words_le f)

theorem space_mono {m' : ℕ} (hn : n ≤ j) (hm : m ≤ m') (hk : k ≤ h) :
    spaceBound n m k ≤ spaceBound j m' h := by
  unfold spaceBound
  gcongr

end CoulombDynamics.Leaf.Expr.Page
