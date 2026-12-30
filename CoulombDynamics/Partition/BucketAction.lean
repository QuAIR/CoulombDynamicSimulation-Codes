module

public import CoulombDynamics.Partition.BucketBound
public import CoulombDynamics.Partition.CoordinateProduct

/-!
# Tensor factorization in the routed physical order
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.Window.System

open ColorWord Model Subsystem
open scoped Matrix.Norms.L2Operator Classical

variable {σ V : Type} {n m g N w b : ℕ} [NeZero b]
  (D : System n m g N w σ V) (p : Span V)
  (c : Fin p.count → ZMod b) (j : ZMod b)

theorem inflate_term (s : Edge (Fin p.count)) (t : ℝ) :
    inflate (separate (D.active p) (Record m g)) (D.localTable p s t) =
      roster p.e p.den D.G s t := by
  refine inflate_slice _ _ (D.roster_supported p s t) ?_
  intro i hi
  obtain ⟨q,_,hq⟩ := Finset.mem_map.mp hi
  exact ⟨q,hq⟩

theorem inflate_child_full (t : ℝ) :
    inflate (separate (D.active p) (Record m g)) (full (child (D.localTable p) c j) t) =
      full (roster (p.bucket c j).e (p.bucket c j).den D.G) t := by
  rw [roster_bucket]
  erw [pull_full]
  rw [full, full, inflate_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [child,child, ← D.inflate_term]
  exact map_smul (inflateL _) _ _

theorem inflate_child_path (T : ℝ) :
    inflate (separate (D.active p) (Record m g)) (path (child (D.localTable p) c j) T) =
      inflate (separate (D.active (p.bucket c j)) (Record m g)) (D.target (p.bucket c j) T) := by
  have h := (D.local_smooth p).child c j
  rw [D.inflate_target, path, ← inflate_ordered _ h.full_continuous h.full_skew, path]
  simp only [D.inflate_child_full]

def activeColor (i : I D.pack p.e) := c (D.label p i)

theorem active_bucket (i : I D.pack p.e) :
    D.active (p.bucket c j) i.val ↔ D.activeColor p c i = j := by
  rw [active, p.bucket_range]
  constructor
  · rintro ⟨q,hq,hc⟩
    have hh : D.label p i = q := p.e.injective ((D.label_spec p i).trans hq.symm)
    exact (congrArg c hh).trans hc
  · exact fun h => ⟨D.label p i,D.label_spec p i,h⟩

def parent (i : I D.pack (p.bucket c j).e) : I D.pack p.e :=
  ⟨i.val,by obtain ⟨q,hq,_⟩ := (p.bucket_range c j).mp i.property; exact ⟨q,hq⟩⟩

theorem parent_color (i : I D.pack (p.bucket c j).e) :
    D.activeColor p c (D.parent p c j i) = j :=
  (D.active_bucket p c j _).mp i.property

def project (x : D.Data p) : D.Data (p.bucket c j) := x ∘ D.parent p c j

def fill (x : D.Data p) : Config n m g :=
  (separate (D.active p) (Record m g)).symm (x,fun _ => D.blank)

theorem project_fill (x : D.Data p) :
    (separate (D.active (p.bucket c j)) (Record m g) (D.fill p x)).1 = D.project p c j x := by
  funext i
  exact merge_active _ x _ (D.parent p c j i)

theorem spectator_iff (x y : D.Data p) :
    (separate (D.active (p.bucket c j)) (Record m g) (D.fill p x)).2 =
      (separate (D.active (p.bucket c j)) (Record m g) (D.fill p y)).2 ↔
      ∀ i, D.activeColor p c i ≠ j → x i = y i := by
  constructor
  · intro h i hi
    have hnc := mt (D.active_bucket p c j i).mp hi
    have hh : D.fill p x i.val = D.fill p y i.val := congrFun h ⟨i.val,hnc⟩
    simpa only [fill,merge_active] using hh
  intro h
  funext i
  change D.fill p x i.val = D.fill p y i.val
  rw [fill,fill,merge_apply,merge_apply]
  split
  · rename_i hi
    exact h _ (mt (D.active_bucket p c j ⟨i.val,hi⟩).mpr i.property)
  · rfl

def kernel (T : ℝ) (j : ZMod b) (x y : D.Data p) : ℂ :=
  D.target (p.bucket c j) T (D.project p c j x) (D.project p c j y)

theorem kernel_local (T : ℝ) : Coordinates.Local (D.activeColor p c) (D.kernel p c T) := by
  intro j x u y v hx hy
  have he : D.project p c j x = D.project p c j u :=
    funext fun i => hx _ (D.parent_color p c j i)
  have hf : D.project p c j y = D.project p c j v :=
    funext fun i => hy _ (D.parent_color p c j i)
  rw [kernel,kernel,he,hf]

theorem kernel_entry (T : ℝ) :
    Coordinates.entrywise (D.activeColor p c) (D.kernel p c T)
      (fun j => path (child (D.localTable p) c j) T) := by
  intro j x y
  have he := congrArg (fun M => M (D.fill p x) (D.fill p y)) (D.inflate_child_path p c j T)
  rw [inflate_apply, inflate_apply, D.project_fill, D.project_fill] at he
  have hxy (z : D.Data p) : separate (D.active p) (Record m g) (D.fill p z) =
      (z, fun _ => D.blank) := Equiv.apply_symm_apply _ _
  rw [hxy, hxy, ite_eq_left rfl] at he
  simp only [D.spectator_iff] at he
  by_cases hs : ∀ i, D.activeColor p c i ≠ j → x i = y i
  · rw [ite_eq_left hs] at he ⊢
    exact he
  · rw [ite_eq_right hs] at he ⊢
    exact he

theorem colored_entries (T : ℝ) (x y : D.Data p) :
    colorPath (D.localTable p) c T x y =
      (Finset.univ.toList.map (fun j => D.kernel p c T j x y)).prod := by
  rw [colorPath_factor (D.local_smooth p) (D.local_recorded p).separated]
  exact Coordinates.full_product _ _ _ (D.kernel_local p c T) (D.kernel_entry p c T) x y

end CoulombDynamics.Partition.Window.System
