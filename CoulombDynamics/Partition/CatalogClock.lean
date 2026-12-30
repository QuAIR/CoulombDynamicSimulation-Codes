module

public import CoulombDynamics.Partition.LeafContract
public import CoulombDynamics.Leaf.WindowSpec

/-!
# Matching the recursive clock to the physical leaf clock

A positive slowdown is optional. The proof uses the exact identity
`speed * duration = physical duration`, covering both the direct table
and the packed one with speed one thirty-second.
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.Window

open ColorWord Model Execution CoulombDynamics.Frame
open scoped Matrix.Norms.L2Operator Classical
set_option synthInstance.maxSize 2048

variable {n m g N w : ℕ} {σ V : Type}
  (C : Leaf.Catalog (Label n σ) V) (idx : V ↪ Fin (2*N)) (src : σ → Bits (Position w))
  (blank : Record m g) {G : Table V (Config n m g)}
  (hg : Smooth G) (hr : Recorded (fun i => C.pack (.inl i)) G)

def systemOf : System n m g N w σ V where
  pack := C.pack
  decode := C.decode
  index := idx
  src := src
  blank := blank
  G := G
  decode_pack := Leaf.WindowSpec.decoded C
  pack_decode v r i h := ((C.correct v r (.inl i)).mp h).1
  smooth := hg
  recorded := hr

variable [Fintype σ] [de : DecidableEq V]
  {F : GeneratorTable n m g σ} {u speed δ τ : ℝ}

theorem roster_total (p : Span V) (h₀ : ∀ t, Leaf.cluster C.pack ∅ F t = 0)
    (he : ∀ s t, G s t = speed • Leaf.cluster C.pack s.val F (u + speed*t)) (t : ℝ) :
    full (roster p.e p.den G) t = speed • C.generator p.e p.den F (u + speed*t) := by
  let B := fun (s : Finset V) (t : ℝ) => speed • Leaf.cluster C.pack s F (u + speed*t)
  have hm : G = nonemptyTable B := funext fun s => funext fun t => he s t
  rw [hm, full_roster (B := B) (by intro s; simp [B,h₀]), Leaf.Catalog.generator,
    Leaf.activeSum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun s _ => smul_comm _ _ _

theorem local_total (p : Span V) (h₀ : ∀ t, Leaf.cluster C.pack ∅ F t = 0)
    (he : ∀ s t, G s t = speed • Leaf.cluster C.pack s.val F (u + speed*t)) (t : ℝ) :
    full ((systemOf C idx src blank hg hr).localTable p) t =
      speed • Leaf.WindowSpec.generator C p.e p.den F (fun _ => blank) (u + speed*t) := by
  have hd : de = (fun a b => Classical.propDecidable (a = b)) := Subsingleton.elim _ _
  subst de
  let r := Leaf.WindowSpec.active C.pack p.e
  let L := Subsystem.sliceL (Subsystem.separate r (Record m g)) (fun _ => blank)
  have hs : full ((systemOf C idx src blank hg hr).localTable p) t =
      L (full (roster p.e p.den G) t) := by
    rw [full, full, map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    have heq : Subsystem.separate ((systemOf C idx src blank hg hr).active p) (Record m g) =
        Subsystem.separate r (Record m g) := by
      exact congrArg (fun d : DecidablePred r => @Subsystem.separate _ r d (Record m g))
        (Subsingleton.elim _ _)
    unfold System.localTable
    rw [heq]
    rfl
  rw [hs, roster_total C p h₀ he, map_smul]
  rfl

theorem target_affine (p : Span V) (h₀ : ∀ t, Leaf.cluster C.pack ∅ F t = 0)
    (he : ∀ s t, G s t = speed • Leaf.cluster C.pack s.val F (u + speed*t))
    (hδ : speed * τ = δ) :
    (systemOf C idx src blank hg hr).target p τ =
      Frame.ordered (Leaf.affine (Leaf.WindowSpec.generator C p.e p.den F (fun _ => blank)) u δ) 1 := by
  have hd : de = (fun a b => Classical.propDecidable (a = b)) := Subsingleton.elim _ _
  subst de
  let D := systemOf C idx src blank hg hr
  have h := D.local_smooth p
  have hs : D.target p τ = Frame.ordered (Leaf.affine (full (D.localTable p)) 0 τ) 1 := by
    rw [Leaf.affine_ordered h.full_continuous h.full_skew]
    simp only [mul_one, zero_add, ordered_zero, Matrix.conjTranspose_one]
    rfl
  rw [hs]
  congr 1
  funext t
  rw [Leaf.affine, zero_add, local_total C idx src blank hg hr p h₀ he]
  erw [smul_smul]
  rw [mul_comm τ speed, hδ, ← mul_assoc, hδ, Leaf.affine]
  rfl


theorem unit_error_exp (Q : ℕ) : unitError Q ≤ Real.exp (-(Q : ℝ) / 4) := by
  rw [unitError, show -(Q : ℝ) / 4 = Q * (-(1 : ℝ) / 4) by ring, Real.exp_natCast_mul]
  have h : 1 / (2:ℝ) ^ Q = (1/2:ℝ)^Q := by rw [div_pow,one_pow]
  rw [h]
  exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (-(1 : ℝ) / 4)]) _

end CoulombDynamics.Partition.Window
