module

public import CoulombDynamics.Execution.Built

/-!
# Constructing short and long loops from an indexed circuit generator
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Execution

open Model Matrix

variable {n m g w d R l r : ℕ} {G ε : ℝ} {S : (Config n m g → ℂ) → Prop}

namespace Built

theorem sequence (U V : ℕ → Op n m g) (h₀ : U 0 = 1)
    (hu : ∀ i < R, U i ∈ unitaryGroup _ ℂ)
    (hs : ∀ i < R, ∀ ψ, S ψ → S (U i *ᵥ ψ))
    (hv : ∀ i < R, V i * U i = U (i+1))
    (hp : ∀ i < R, Built S (V i) ε w G d l r) :
    let p := fun i : Fin R => (hp i.val i.isLt).p
    Clean (legal n m g (Fin w)) S ((List.finRange R).flatMap p) (U R) (R*ε) ∧
      (((List.finRange R).flatMap p).length:ℝ) ≤ R*G ∧
      RunsIn ((List.finRange R).flatMap p) (R*d) := by
  let p := fun i : Fin R => (hp i.val i.isLt).p
  dsimp only
  let a (i : ℕ) : DataProgram n m g w := if hi : i < R then p ⟨i,hi⟩ else []
  have ha : (List.finRange R).flatMap p = (List.range R).flatMap a := by
    have he : (List.finRange R).map Fin.val = List.range R := by
      apply List.ext_getElem <;> simp
    rw [← he,List.flatMap_map]
    exact List.flatMap_congr (fun i _ => by simp [a])
  rw [ha]
  suffices ∀ j, j ≤ R → Clean (legal n m g (Fin w)) S ((List.range j).flatMap a) (U j) (j*ε) ∧
      (((List.range j).flatMap a).length:ℝ) ≤ j*G ∧
      RunsIn ((List.range j).flatMap a) (j*d) from this _ le_rfl
  intro j
  induction j with
  | zero =>
    intro _
    simp only [List.range_zero,List.flatMap_nil,h₀,Nat.cast_zero,zero_mul]
    exact ⟨Clean.nil _ _,by simp,RunsIn.empty⟩
  | succ j ih =>
    intro hj
    have hj' : j < R := hj
    obtain ⟨hc,hg,hd⟩ := ih hj'.le
    have hc' := (hp j hj').clean
    have hg' := (hp j hj').length
    have hd' := (hp j hj').depth
    have ht := hc.append hc' (hu j hj') (hs j hj')
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,
      show a j = p ⟨j,hj'⟩ from dite_eq_left hj',← hv j hj',
      Nat.cast_succ,add_mul,one_mul,add_mul,one_mul,Nat.succ_mul j d]
    refine ⟨ht,?_,hd.serial hd'⟩
    rw [List.length_append,Nat.cast_add]
    exact add_le_add hg hg'

def repeatShort (U V : ℕ → Op n m g) (h₀ : U 0 = 1)
    (hu : ∀ i < R, U i ∈ unitaryGroup _ ℂ)
    (hs : ∀ i < R, ∀ ψ, S ψ → S (U i *ᵥ ψ))
    (hv : ∀ i < R, V i * U i = U (i+1))
    (hp : ∀ i < R, Built S (V i) ε w G d l r) :
    Built S (U R) (R*ε) w (R*G) (R*d) l (R*r+1+r+1) := by
  let p : Fin R → DataProgram n m g w := fun i => (hp i.val i.isLt).p
  have h := sequence U V h₀ hu hs hv hp
  refine ⟨(List.finRange R).flatMap p,h.1,h.2.1,h.2.2,
    .flatMap (List.finRange R) (f:=p) (fun i => (hp i.val i.isLt).printable.mono (by omega)),?_⟩
  exact (Uniform.Walk.loop (f:=p) (fun i => (hp i.val i.isLt).walk)).mono le_rfl (by omega) (by omega)

/-- Long evolutions use one loop. The number of visits is proportional to
the number of intervals, while the stack grows by only one frame. -/
def iterate (U V : ℕ → Op n m g) (h₀ : U 0 = 1)
    (hu : ∀ i < R, U i ∈ unitaryGroup _ ℂ)
    (hs : ∀ i < R, ∀ ψ, S ψ → S (U i *ᵥ ψ))
    (hv : ∀ i < R, V i * U i = U (i+1)) (hn : 1 ≤ n) (hl : R*n ≤ l)
    (hp : ∀ i < R, Built S (V i) ε w G d n r) :
    Built S (U R) (R*ε) w (R*G) (R*d) l (2*r+1) := by
  let p : Fin R → DataProgram n m g w := fun i => (hp i.val i.isLt).p
  have h := sequence U V h₀ hu hs hv hp
  have h₁ : R ≤ l := (Nat.le_mul_of_pos_right _ hn).trans hl
  have h₂ : ∑ _ : Fin R, n ≤ 1*l := by simpa using hl
  refine ⟨(List.finRange R).flatMap p,h.1,h.2.1,h.2.2,
    .flatMap (List.finRange R) (f:=p) (fun i => (hp i.val i.isLt).printable.mono (by omega)),?_⟩
  exact (Uniform.Walk.variableRows (f:=p) (u:=fun _ : Fin R => n)
    (fun i => (hp i.val i.isLt).walk) h₁ h₂).mono le_rfl le_rfl (by omega)

def shared_inverse {A B : Op n m g} {G' δ : ℝ} {d' r' : ℕ}
    (h : Built S A ε w G d l r) (k : Built S B δ w G' d' l r')
    (ha : A ∈ unitaryGroup _ ℂ) (hb : B ∈ unitaryGroup _ ℂ)
    (ha' : ∀ ψ, S ψ → S (Aᴴ *ᵥ ψ)) (hb' : ∀ ψ, S ψ → S (B *ᵥ ψ)) :
    Built S (A * B * Aᴴ) (ε+δ+ε) w (G+G'+G) (d+d'+d) l (r+r'+1+r+1) := by
  let ⟨p,hp,hg,hd,ha₀,x⟩ := h
  let ⟨q,hq,hg',hd',hb₀,y⟩ := k
  have hi : Aᴴ ∈ unitaryGroup _ ℂ := by
    rw [mem_unitaryGroup_iff]
    change Aᴴ * Aᴴᴴ = 1
    rw [conjTranspose_conjTranspose]
    exact ha.1
  have hfi := (hp.inverse ha ha').append hq hi ha'
  have hc : B * Aᴴ ∈ unitaryGroup _ ℂ := (unitaryGroup _ ℂ).mul_mem hb hi
  have hs : ∀ ψ, S ψ → S ((B * Aᴴ) *ᵥ ψ) := by
    intro ψ hψ
    rw [← mulVec_mulVec]
    exact hb' _ (ha' ψ hψ)
  refine ⟨Program.inverse p ++ q ++ p,?_,?_,(hd.inverse.serial hd').serial hd,
    ((ha₀.inverse.mono (by omega)).append (hb₀.mono (by omega))).append (ha₀.mono (by omega)),
    ((x.inverse.append y).append x).mono le_rfl le_rfl (by omega)⟩
  · rw [mul_assoc]
    exact hfi.append hp hc hs
  · simp only [List.length_append,Program.length_inverse,Nat.cast_add]
    exact add_le_add (add_le_add hg hg') hg

end Built

end CoulombDynamics.Execution
