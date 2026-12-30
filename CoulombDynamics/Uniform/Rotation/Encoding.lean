module

public import CoulombDynamics.Uniform.Rotation.Script
public import CoulombDynamics.Execution.PrintableGates

/-!
# A finite instruction format for every precision
-/

@[expose] public section
namespace CoulombDynamics.Uniform.Rotation

open Execution Model Matrix CoulombDynamics.Partition

open Formula CoulombDynamics.Frame

variable {W : Type} {p : Code W} {q : Program W} {w : ℕ}

theorem exact_fraction {x : ℝ} (h : Height w x) :
    ∃ u : Formula, u.cost ≤ 2*w+4 ∧ u.eval.value = x := by
  obtain ⟨a,d,_,ha,hd,rfl⟩ := h
  refine ⟨(int a).div (natural d),?_,by simp⟩
  rw [cost_div,cost]
  have := cost_natural hd
  have := (Nat.clog_le_iff_le_pow (by decide : 1 < (2:ℕ))).mpr ha
  omega

theorem script {a : Pulse} (h : Pulse.Printable w a) :
    ∃ s : Script, s.price ≤ 4*w+8 ∧ s.Matches a := by
  obtain ⟨u,hu,he⟩ := exact_fraction h.1
  rcases h.2 with ht|⟨t,ht,ht'⟩
  · obtain ⟨v,hv,he'⟩ := exact_fraction ht
    exact ⟨⟨u,v,false⟩,show u.cost+v.cost ≤ _ by omega,he,he'⟩
  · obtain ⟨v,hv,he'⟩ := exact_fraction ht
    exact ⟨⟨u,v,true⟩,show u.cost+v.cost ≤ _ by omega,he,by simpa [he'] using ht'.symm⟩

abbrev Source (W : Type) := Opcode W × Script

def generate (b : ℕ) (s : Source W) : Entry W b := (s.1,s.2.sample b)

inductive Describes (w : ℕ) : Code W → List (Source W) → Prop
  | nil : Describes w [] []
  | cons {p : Code W} {t : List (Source W)} (i : Instruction W) (s : Script)
      (hc : s.price ≤ 4*w+8) (hm : s.Matches (original i)) (h : Describes w p t) :
      Describes w (i::p) ((shape i,s)::t)

theorem describe (hp : Code.Printable w p) : ∃ t, Describes w p t := by
  induction p with
  | nil => exact ⟨[],.nil⟩
  | cons i p ih =>
    obtain ⟨t,ht⟩ := ih (fun a ha => hp a (List.mem_cons_of_mem i ha))
    obtain ⟨s,hc,hm⟩ := script (hp i List.mem_cons_self)
    have hi : original i = i.pulse := by cases i <;> rfl
    exact ⟨_,.cons i s hc (hi.symm ▸ hm) ht⟩

theorem Describes.transcript {t : List (Source W)} (h : Describes w p t) (b : ℕ) :
    Transcript b p (t.map (generate b)) := by
  induction h with
  | nil => exact .nil
  | cons i s hc hm h ih =>
    obtain ⟨v,hv⟩ := s.sampled hm b
    rw [List.map_cons,generate]
    simp only [hv]
    exact .cons i v ih

theorem Describes.price {t : List (Source W)} (h : Describes w p t) :
    ∀ i ∈ t, i.2.price ≤ 4*w+8 := by
  induction h with
  | nil => simp
  | cons i s hc hm h ih =>
    intro j hj
    rcases List.mem_cons.mp hj with rfl|hj
    · exact hc
    exact ih _ hj

theorem integer_tape [Fintype W] [DecidableEq W] (h : Program.Printable w q) :
    ∃ t : List (Source W), t.length = q.length ∧ (∀ i ∈ t, i.2.price ≤ 4*w+8) ∧
      ∀ b, Execution.Pointwise (unitError b) q (run (t.map (generate b))) := by
  obtain ⟨p,rfl,hp⟩ := h.code
  obtain ⟨t,ht⟩ := describe hp
  exact ⟨t,by simpa using (ht.transcript 0).length,ht.price,fun b => (ht.transcript b).pointwise⟩

end CoulombDynamics.Uniform.Rotation
