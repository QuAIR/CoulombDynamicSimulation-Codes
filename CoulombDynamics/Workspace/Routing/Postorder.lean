module

public import CoulombDynamics.Workspace.Routing.Partition

/-!
# A postorder cursor for the stable partition

An internal node is identified by a contiguous segment of the array.
Its two subtrees have lengths determined by the split sizes. Computing
the j-th node follows one branch and keeps only the current segment.
-/

@[expose] public section
namespace CoulombDynamics.Workspace.Routing

structure Segment (n : ℕ) where
  base : ℕ
  width : ℕ
  inside : base + width ≤ n

namespace Segment

variable {n k j : ℕ}

def full (n : ℕ) : Segment n := ⟨0,n,by omega⟩

def left (u : Segment n) : Segment n := ⟨u.base,u.width/2,by have := u.inside; omega⟩

def right (u : Segment n) : Segment n :=
  ⟨u.base+u.width/2,u.width-u.width/2,by have := u.inside; omega⟩

def addr (u : Segment n) : Fin u.width ↪ Fin n where
  toFun i := ⟨u.base+i.val,by have := u.inside; omega⟩
  inj' := by intro i j h; exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))

theorem left_addr (u : Segment n) :
    (leftAddr (halfBound u.width)).trans u.addr = u.left.addr := rfl

theorem right_addr (u : Segment n) :
    (rightAddr (halfBound u.width)).trans u.addr = u.right.addr := by
  apply Function.Embedding.ext
  intro i
  apply Fin.ext
  exact (Nat.add_assoc _ _ _).symm

def nodes : ℕ → Segment n → List (Segment n)
  | 0, _ => []
  | k+1,u =>
    if 1 < u.width then nodes k u.left ++ nodes k u.right ++ [u] else []

def locate : ℕ → Segment n → ℕ → Segment n
  | 0,u,_ => u
  | k+1,u,j =>
    if j < u.width/2-1 then locate k u.left j
    else if j < u.width-2 then locate k u.right (j-(u.width/2-1))
    else u

theorem count (u : Segment n) (h : u.width ≤ 2^k) :
    (nodes k u).length = u.width-1 := by
  induction k generalizing u with
  | zero => simp only [nodes,List.length_nil]; rw [pow_zero] at h; omega
  | succ k ih =>
    rw [pow_succ] at h
    rw [nodes]
    split
    · rw [List.length_append,List.length_append,List.length_singleton,
        ih u.left (by simp only [left]; omega),ih u.right (by simp only [right]; omega)]
      simp only [left,right]
      omega
    simp only [List.length_nil]
    omega

theorem work (k : ℕ) (u : Segment n) : ((nodes k u).map width).sum ≤ k*u.width := by
  induction k generalizing u with
  | zero => simp [nodes]
  | succ k ih =>
    rw [nodes]
    split
    · have ha := ih u.left
      have hb := ih u.right
      simp only [List.map_append,List.sum_append,List.map_singleton,List.sum_singleton,Nat.succ_mul]
      have he : k*u.left.width + k*u.right.width = k*u.width := by
        rw [← Nat.mul_add]
        congr 1
        simp only [left,right]
        omega
      omega
    simp

theorem get_node (u : Segment n) (h : u.width ≤ 2^k) (hj : j < (nodes k u).length) :
    (nodes k u)[j] = locate k u j := by
  induction k generalizing u j with
  | zero => simp [nodes] at hj
  | succ k ih =>
    have hc := count u h
    have hw : 1 < u.width := by omega
    rw [pow_succ] at h
    have ha : u.left.width ≤ 2^k := by simp only [left]; omega
    have hb : u.right.width ≤ 2^k := by simp only [right]; omega
    have hl : (nodes k u.left).length = u.width/2-1 := count _ ha
    have hr : (nodes k u.left ++ nodes k u.right).length = u.width-2 := by
      rw [List.length_append,hl,count _ hb]
      simp only [right]
      omega
    simp only [nodes,ite_eq_left hw,locate]
    by_cases ht : j < u.width-2
    · rw [List.getElem_append_left (by omega)]
      by_cases hh : j < u.width/2-1
      · rw [ite_eq_left hh,List.getElem_append_left (by omega)]
        exact ih u.left ha _
      rw [ite_eq_right hh,ite_eq_left ht,List.getElem_append_right (by omega),← hl]
      exact ih u.right hb _
    rw [ite_eq_right (by omega : ¬j < u.width/2-1),ite_eq_right ht,
      List.getElem_append_right (by omega)]
    simp

theorem table (u : Segment n) (h : u.width ≤ 2^k) :
    nodes k u = (List.finRange (u.width-1)).map (fun i => locate k u i.val) := by
  apply List.ext_getElem
  · simp [count u h]
  intro i hi hi'
  rw [get_node u h hi,List.getElem_map,List.getElem_finRange]
  rfl

end Segment
end CoulombDynamics.Workspace.Routing
