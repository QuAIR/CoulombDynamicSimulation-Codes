module

public import CoulombDynamics.Workspace.Borrow.LoadedCall

/-!
# The actual packed subgroup and the abstract color

Any enumeration of the selected color gives the same operator. This
allows the scanner's sorted enumeration, including on empty colors.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Borrow

open Execution Matrix Function.Embedding CoulombDynamics.Partition
open CoulombDynamics.Partition.ColorWord
open scoped Classical Matrix.Norms.L2Operator

variable {V I J : Type} {W b N P n m g w : ℕ}

def fullExtension (G : Table V I) (s : Finset V) : ℝ → Matrix I I ℂ :=
  if h : s.Nonempty then G ⟨s,h⟩ else 0

theorem extension_table (G : Table V I) : nonemptyTable (fullExtension G) = G := by
  funext e
  rw [nonemptyTable,fullExtension,dite_eq_left e.property]

theorem byColor [Fintype V] [Fintype J] (e : J ↪ V) (c : V → ZMod b) (j : ZMod b)
    (he : ∀ v, v ∈ Set.range e ↔ c v = j) (G : Table V I) :
    full (roster e b G) = full (child G c j) := by
  let g : J → Fiber c j := fun i => ⟨e i,(he _).mp ⟨i,rfl⟩⟩
  have hg : Function.Bijective g := by
    constructor
    · exact fun i k h => e.injective (congrArg Subtype.val h)
    rintro ⟨v,hv⟩
    obtain ⟨i,hi⟩ := (he v).mpr hv
    exact ⟨i,Subtype.ext hi⟩
  let φ := Equiv.ofBijective g hg
  let d := subtype (fun v => c v = j)
  have hd : φ.toEmbedding.trans d = e := rfl
  have h₀ (t : ℝ) : fullExtension G ∅ t = 0 := by simp [fullExtension]
  funext t
  change _ = full (roster d b G) t
  rw [← extension_table G,full_roster h₀,full_roster_equiv h₀ d φ,hd]

theorem bounded_roster [Fintype I] [DecidableEq I] {slots : ℕ} {G : Table V I} {ξ T : ℝ}
    (h : Bounded slots P ξ T G) (hξ : 0 ≤ ξ) (e : J ↪ V)
    (hb : 0 < b) (hn : 0 < n) (hs : b*n ≤ slots) :
    Bounded n P ξ T (roster e b G) := by
  have hs' : 0 < slots := lt_of_lt_of_le (by positivity) hs
  have hd : (b : ℝ) * (slots : ℝ)⁻¹ ≤ (n : ℝ)⁻¹ := by
    rw [← div_eq_mul_inv, le_inv_comm₀ (by positivity) (by positivity)]
    rw [inv_div,le_div_iff₀ (by positivity),mul_comm]
    exact_mod_cast hs
  have hc (s : Edge J) : (mapEdge e s).val.card = s.val.card := Finset.card_map _
  refine ⟨fun s => (h.continuous (mapEdge e s)).const_smul ((b:ℝ) ^ (s.val.card-1)),?_,?_⟩
  · intro s t ht
    rw [roster,norm_smul,Real.norm_of_nonneg (by positivity)]
    refine (mul_le_mul_of_nonneg_left (h.norm _ t ht) (by positivity)).trans ?_
    rw [envelope,envelope,hc,← mul_assoc,← mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hd _) (by positivity)
  intro s t ht he
  rw [← hc s]
  exact h.size _ t ht (fun h0 => he (by simp [roster,h0]))

theorem inflated_replica {α : Type} [DecidableEq α] (p : Fin n → Prop) [DecidablePred p]
    (L : Matrix (Subtype p → α) (Subtype p → α) ℂ) :
    Subsystem.inflate (Subsystem.separate p α) L = replica (subtype p) L := by
  ext x y
  rw [Subsystem.inflate_apply,replica_apply]
  have he : (Subsystem.separate p α x).2 = (Subsystem.separate p α y).2 ↔
      ∀ i, i ∉ Set.range (subtype p) → x i = y i := by
    constructor
    · intro h i hi
      exact congrFun h ⟨i,by intro hp; exact hi ⟨⟨i,hp⟩,rfl⟩⟩
    intro h
    funext i
    exact h i.val (by rintro ⟨k,hk⟩; exact i.property ((show k.val = i.val from hk) ▸ k.property))
  by_cases h : (Subsystem.separate p α x).2 = (Subsystem.separate p α y).2
  · rw [ite_eq_left h,ite_eq_left (he.mp h),mul_one]
    rfl
  rw [ite_eq_right h,ite_eq_right (mt he.mpr h),mul_zero]

theorem color_replica [Fintype V] {σ : Type} (D : Window.System n m g N w σ V) (p : Window.Span V)
    (c : V → ZMod p.den) (j : ZMod p.den) (he : ∀ v, v ∈ Set.range p.e ↔ c v = j) (T : ℝ) :
    path (child D.G c j) T = replica (subtype (D.active p)) (D.target p T) := by
  rw [← inflated_replica,D.inflate_target,path,path,byColor p.e c j he]

end CoulombDynamics.Workspace.Borrow
