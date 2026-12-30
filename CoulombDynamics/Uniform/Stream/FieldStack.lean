module

public import CoulombDynamics.Uniform.Stream.FieldTime

/-!
# Bounded storage of the mask machine

All machine outputs are words at the indicated precision. At most
eight stack entries are added per command, including during recursive
subproducts. The stack height bound below also covers empty prefixes.
-/

@[expose] public section
namespace CoulombDynamics.Uniform.Field.Tape

open Machine

variable {B w : ℕ} {s : List ℕ}

def slotBits (B : ℕ) :=
  B+1 + Machine.width parts B + Machine.width binary B +
    Machine.width join B + Machine.width extract B

theorem tick_lt (F : Reg → Formula) (v : State) (i : Reg)
    (h : Machine.width F B ≤ w) : exec F B v i < 2^w := by
  rw [exec,tick,Expr.execute]
  exact (Expr.limited_lt _ _ _).trans_le (Nat.pow_le_pow_right (by decide) h)

theorem slot_lt (h : Fits w s) (j : ℕ) : slot s j < 2^w := by
  unfold slot
  by_cases hj : j < s.length
  · rw [List.getElem?_eq_getElem hj,Option.getD_some]
    exact h _ (List.getElem_mem _)
  rw [List.getElem?_eq_none (Nat.le_of_not_gt hj),Option.getD_none]
  exact Nat.two_pow_pos _

theorem tail_fits (h : Fits w s) (k : ℕ) : Fits w (s.drop k) :=
  fun _ ha => h _ (List.mem_of_mem_drop ha)

theorem push_fits {z : ℕ} {u : List ℕ} : Fits w (z::u) ↔ z < 2^w ∧ Fits w u := by
  simp [Fits]

theorem height_one (B : ℕ) (s : List ℕ) (c : Cmd) :
    (runOne B s c).length ≤ s.length+8 := by
  cases c <;> simp only [runOne,List.length_cons,List.length_append,List.length_nil,
    List.length_drop] <;> omega

theorem stable {c : Cmd} (hc : Legal B c) (hs : Fits (slotBits B) s) :
    Fits (slotBits B) (runOne B s c) := by
  have hp (v : State) (i : Reg) := tick_lt (B:=B) (w:=slotBits B) parts v i
    (by unfold slotBits; omega)
  have hb {i : ℕ} (hi : i ≤ B) : basisMask B i < 2^slotBits B := by
    rw [basisMask_eq hi]
    exact Nat.pow_lt_pow_right (by decide) (by unfold slotBits; omega)
  cases c <;> simp only [Legal,runOne,List.cons_append,List.nil_append,push_fits] at hc ⊢
  · exact ⟨hb hc.1,hb hc.2.1,hb hc.2.2,hs⟩
  · exact ⟨tick_lt _ _ _ (by unfold slotBits; omega),tail_fits hs _⟩
  · exact ⟨hp _ _,hp _ _,hp _ _,hp _ _,hp _ _,hp _ _,hp _ _,hp _ _,tail_fits hs _⟩
  · exact ⟨slot_lt hs _,slot_lt hs _,hs⟩
  · exact ⟨slot_lt hs _,slot_lt hs _,hs⟩
  · exact ⟨slot_lt hs _,slot_lt hs _,slot_lt hs _,slot_lt hs _,slot_lt hs _,
      slot_lt hs _,slot_lt hs _,tail_fits hs _⟩
  · exact ⟨slot_lt hs _,slot_lt hs _,hs⟩
  · exact ⟨tick_lt _ _ _ (by unfold slotBits; omega),tail_fits hs _⟩
  · exact ⟨tick_lt _ _ _ (by unfold slotBits; omega),tail_fits hs _⟩

theorem stays {l : List Cmd} (hl : ∀ c ∈ l, Legal B c) (hs : Fits (slotBits B) s) :
    Fits (slotBits B) (l.foldl (runOne B) s) ∧
      (l.foldl (runOne B) s).length ≤ s.length+8*l.length := by
  induction l generalizing s with
  | nil => exact ⟨hs,le_rfl⟩
  | cons c cs ih =>
    obtain ⟨hu,hv⟩ := ih (fun c hc => hl c (by simp [hc])) (stable (hl c (by simp)) hs)
    rw [List.foldl_cons,List.length_cons]
    have := height_one B s c
    exact ⟨hu,by omega⟩

theorem peak {n i j m : ℕ} (h : 2^n ≤ B) (hi : i ≤ B) (hj : j ≤ B) (hm : m ≤ B) (k : ℕ) :
    let s := ((generate n i j m).take k).foldl (runOne B) []
    Fits (slotBits B) s ∧ s.length ≤ 8*commands B := by
  have hl := legal h hi hj hm
  have ht : ∀ c ∈ (generate n i j m).take k, Legal B c :=
    fun c hc => hl c (List.mem_of_mem_take hc)
  have hs := stays (s:=[]) ht (by simp [Fits])
  exact ⟨hs.1,hs.2.trans (by
    rw [List.length_nil,Nat.zero_add,List.length_take]
    exact Nat.mul_le_mul_left _ ((min_le_right _ _).trans (count h i j m)))⟩

end CoulombDynamics.Uniform.Field.Tape
