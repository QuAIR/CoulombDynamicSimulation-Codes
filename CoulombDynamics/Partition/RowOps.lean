module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Partition.Scan
public import CoulombDynamics.Partition.Literals

/-!
# Parallel row operations used in constructing a fresh layout
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.Parallel

open Workspace Workspace.Routing Execution
set_option synthInstance.maxSize 2048

variable {I O X A B : Type} [Fintype I] [Address I] [DecidableEq I] [Fintype O] [DecidableEq O]
  [Fintype X] [DecidableEq X] [Fintype A] [Address A] [DecidableEq A] [Fintype B] [Address B] [DecidableEq B]
  {n m a b : ℕ}

def get (x : Bits (Block n A)) (i : Fin n) : Bits A := fun j => x (i,j)

def zip (p : Network X (Block n A)) (q : Network X (Block n B)) :
    Network X (Block n (A ⊕ B)) :=
  (p.fork q).thenNet (permute (Equiv.prodSumDistrib _ _ _).toEmbedding)

theorem get_zip (p : Network X (Block n A)) (q : Network X (Block n B))
    (x : Bits X) (i : Fin n) :
    get ((zip p q).run x) i = Sum.elim (get (p.run x) i) (get (q.run x) i) := by
  funext j
  cases j <;> rfl

theorem zip_rate {p : Network X (Block n A)} {q : Network X (Block n B)}
    (hp : Rate p n a) (hq : Rate q n b) :
    Rate (zip p q) n (a+b+(Fintype.card A+Fintype.card B+1)+(Fintype.card A+Fintype.card B)) := by
  apply (hp.fork hq).compose
  · apply permute_rate
    · simp only [Block,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin]
      exact Nat.mul_le_mul_left _ (Nat.le_succ _)
    · omega
  · simp [Block,Nat.mul_add,Fintype.card_prod]

def applyRows (p : Network X (Block n I)) (q : Network I O) := p.thenNet (rows (Fin n) q)

theorem get_applyRows (p : Network X (Block n I)) (q : Network I O) (x : Bits X) (i : Fin n) :
    get ((applyRows p q).run x) i = q.run (get (p.run x) i) := rfl

theorem applyRows_rate {p : Network X (Block n I)} (hp : Rate p n a) (q : Network I O) :
    Rate (applyRows p q) n (a+q.size+Fintype.card I) := by
  exact hp.compose (row_rate n q) (by simp [Block,Fintype.card_prod])

def keep (n : ℕ) (A : Type) [Fintype A] [Address A] [DecidableEq A] :=
  permute (Function.Embedding.refl (Block n A))

theorem keep_rate (n : ℕ) (A : Type) [Fintype A] [Address A] [DecidableEq A] :
    Rate (keep n A) n (Fintype.card A + 1) := by
  apply permute_rate
  · simp [Block,Fintype.card_prod,Nat.mul_add]
  · omega

def reverseRows (n : ℕ) (A : Type) [Fintype A] [Address A] [DecidableEq A] : Network (Block n A) (Block n A) :=
  permute (Fin.revPerm.toEmbedding.prodMap (Function.Embedding.refl A))

theorem get_reverse (x : Bits (Block n A)) (i : Fin n) :
    get ((reverseRows n A).run x) i = get x i.rev := rfl

theorem reverse_rate (n : ℕ) (A : Type) [Fintype A] [Address A] [DecidableEq A] :
    Rate (reverseRows n A) n (Fintype.card A+1) := by
  apply permute_rate
  · simp [Block,Fintype.card_prod,Nat.mul_add]
  · omega

def transposePort : (Fin m × Block n A) ↪ Block n (Fin m × A) where
  toFun | (j,i,a) => (i,j,a)
  inj' := by rintro ⟨j,i,a⟩ ⟨l,k,b⟩ h; simp_all

def columns (m : ℕ) (p : Network (Block n A) (Block n B)) :
    Network (Block n (Fin m × A)) (Block n (Fin m × B)) :=
  ((permute transposePort).thenNet (rows (Fin m) p)).thenNet (permute transposePort)

theorem get_columns (p : Network (Block n A) (Block n B))
    (x : Bits (Block n (Fin m × A))) (i : Fin n) (j : Fin m) (b : B) :
    get ((columns m p).run x) i (j,b) =
      get (p.run (fun t => x (t.1,j,t.2))) i b := rfl

theorem columns_rate (m : ℕ) {p : Network (Block n A) (Block n B)} (h : Rate p n a) :
    Rate (columns m p) n
      ((m*Fintype.card A+1) + (m*a+a) + m*Fintype.card A + (m*Fintype.card B+1) + m*Fintype.card B) := by
  have hr : Rate (rows (Fin m) p) n (m*a+a) := by
    have hh := rows_rate (Fin m) h
    constructor
    · rw [Nat.mul_add]
      apply le_add_right
      simpa only [Fintype.card_fin, Nat.mul_assoc, Nat.mul_left_comm m n] using hh.size
    · exact hh.depth.weaken (Nat.le_add_left ..)
  apply Rate.compose
  · refine Rate.compose ?_ hr ?_
    · apply permute_rate
      · simp only [Block,Fintype.card_prod,Fintype.card_fin]
        rw [Nat.mul_left_comm m n, Nat.mul_add]
        omega
      · omega
    · simp [Block,Fintype.card_prod,Nat.mul_left_comm m n]
  · apply permute_rate
    · simp [Block,Fintype.card_prod,Nat.mul_add]
    · omega
  · simp [Block,Fintype.card_prod,Nat.mul_left_comm m n]

end CoulombDynamics.Partition.Parallel
