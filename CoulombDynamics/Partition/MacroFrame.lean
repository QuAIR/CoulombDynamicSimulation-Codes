module

public import CoulombDynamics.Partition.MacroPlan
public import CoulombDynamics.Partition.Visit

/-!
# Compiling one level into relative wire locations

A frame builder receives the address map of its data and the beginning
of its scratch space. Its link certificate fixes the same scratch order
for every placement, including the reverse of each use.
-/

@[expose] public section
noncomputable section

namespace CoulombDynamics.Partition.Macro

open Execution CoulombDynamics.Uniform

variable {D E X Y : Type} {m n : ℕ}

def join (u : X ≃ Fin m) (v : Y ≃ Fin n) : X ⊕ Y ≃ Fin (m+n) :=
  (Equiv.sumCongr u v).trans finSumFinEquiv

def side (f : D → ℕ) (o : ℕ) (u : X ≃ Fin m) : D ⊕ X → ℕ :=
  Sum.elim f (fun x => o + (u x).val)

theorem left_side (f : D → ℕ) (o : ℕ) (u : X ≃ Fin m) (v : Y ≃ Fin n) :
    side f o (join u v) ∘ Procedure.wires Function.Embedding.inl = side f o u := by
  funext i
  cases i <;> rfl

theorem right_side (f : D → ℕ) (o : ℕ) (u : X ≃ Fin m) (v : Y ≃ Fin n) :
    side f o (join u v) ∘ Procedure.wires Function.Embedding.inr = side f (o+m) v := by
  funext i
  cases i with
  | inl => rfl
  | inr y => exact (Nat.add_assoc o m (v y).val).symm

theorem alloc_side (f : D → ℕ) (o : ℕ) (u : X ≃ Fin m) (v : Y ≃ Fin n) :
    side f o (join u v) ∘ (Equiv.sumAssoc D X Y).toEmbedding =
      side (side f o u) (o+m) v := by
  funext i
  rcases i with (d|x)|y
  · rfl
  · rfl
  exact (Nat.add_assoc o m (v y).val).symm

structure Part (D : Type) where
  need : ℕ
  assemble : (D → ℕ) → ℕ → Plan

namespace Part

def empty (D : Type) : Part D := ⟨0,fun _ _ => .block (.leaf [])⟩

def raw (x : Stream (Gate D)) : Part D :=
  ⟨0,fun f _ => .block (x.map (stamp f))⟩

def atom (u : X ≃ Fin m) (x : Stream (Gate (D ⊕ X))) : Part D :=
  ⟨m,fun f o => .block (x.map (stamp (side f o u)))⟩

def serial (p q : Part D) : Part D :=
  ⟨p.need + q.need,fun f o => (p.assemble f o).append (q.assemble f (o+p.need))⟩

def bracket (p q : Part D) : Part D :=
  ⟨p.need + q.need,fun f o =>
    let a := p.assemble f o
    (a.append (q.assemble f (o+p.need))).append a.flip⟩

def finish (p : Part D) (x : Stream (Gate D)) : Part D :=
  ⟨p.need,fun f o => (p.assemble f o).append (.block (adj (x.map (stamp f))))⟩

def allocate (p : Part (D ⊕ X)) (u : X ≃ Fin m) : Part D :=
  ⟨m+p.need,fun f o => p.assemble (side f o u) (o+m)⟩

def place (p : Part D) (e : D ↪ E) : Part E :=
  ⟨p.need,fun f o => p.assemble (f ∘ e) o⟩

def reverse (p : Part D) : Part D :=
  ⟨p.need,fun f o => (p.assemble f o).flip⟩

def recovery (a b c d : Stream (Gate D)) (p q : Part D) : Part D :=
  ((((((raw a).serial p).serial (raw b)).serial q.reverse).serial (raw c)).serial p).finish d

end Part

def Links (r : Job → Stream Line) (p : Part D) (x : Stream (Gate (D ⊕ X))) : Prop :=
  ∃ u : X ≃ Fin p.need, ∀ f o, (p.assemble f o).expand r = x.map (stamp (side f o u))

namespace Links

variable {r : Job → Stream Line} {p q : Part D}
  {x : Stream (Gate (D ⊕ X))} {y : Stream (Gate (D ⊕ Y))}

theorem need_eq [Fintype X] (h : Links r p x) : p.need = Fintype.card X := by
  obtain ⟨u,_⟩ := h
  exact ((Fintype.card_congr u).trans (Fintype.card_fin _)).symm

theorem empty (r : Job → Stream Line) (D : Type) :
    Links r (Part.empty D) (X:=Empty) (.leaf []) := ⟨finZeroEquiv.symm,fun _ _ => rfl⟩

theorem raw (r : Job → Stream Line) (s : Stream (Gate D)) :
    Links r (Part.raw s) (X:=Empty) (s.map (Gate.map Function.Embedding.inl)) := by
  refine ⟨finZeroEquiv.symm,fun f o => ?_⟩
  rw [stamp_on]
  rfl

theorem atom (r : Job → Stream Line) (u : X ≃ Fin m) (s : Stream (Gate (D ⊕ X))) :
    Links r (Part.atom u s) s := ⟨u,fun _ _ => rfl⟩

theorem serial (hp : Links r p x) (hq : Links r q y) :
    Links r (p.serial q) (X:=X ⊕ Y)
      ((x.map (Gate.map (Procedure.wires Function.Embedding.inl))).append
       (y.map (Gate.map (Procedure.wires Function.Embedding.inr)))) := by
  obtain ⟨u,hu⟩ := hp
  obtain ⟨v,hv⟩ := hq
  refine ⟨join u v,fun f o => ?_⟩
  simp only [Part.serial,Plan.expand,Stream.map,hu,hv,stamp_on,left_side,right_side]

theorem bracket (hp : Links r p x) (hq : Links r q y) :
    Links r (p.bracket q) (X:=X ⊕ Y)
      (((x.map (Gate.map (Procedure.wires Function.Embedding.inl))).append
       (y.map (Gate.map (Procedure.wires Function.Embedding.inr)))).append
       ((x.map (Gate.map (Procedure.wires Function.Embedding.inl))).reverse.map Gate.inverse)) := by
  obtain ⟨u,hu⟩ := hp
  obtain ⟨v,hv⟩ := hq
  refine ⟨join u v,fun f o => ?_⟩
  simp only [Part.bracket,Plan.expand,Plan.expand_flip,Stream.map,hu,hv,
    ← stamp_adjoint,stamp_on,left_side,right_side]

theorem finish (hp : Links r p x) (t : Stream (Gate D)) :
    Links r (p.finish t)
      (x.append ((t.map (Gate.map Function.Embedding.inl)).reverse.map Gate.inverse)) := by
  obtain ⟨u,hu⟩ := hp
  refine ⟨u,fun f o => ?_⟩
  simp only [Part.finish,Plan.expand,Stream.map,hu,← stamp_adjoint,stamp_on]
  rfl

theorem allocate {p : Part (D ⊕ X)} {z : Stream (Gate ((D ⊕ X) ⊕ Y))}
    (h : Links r p z) (u : X ≃ Fin m) :
    Links r (p.allocate u) (z.map (Gate.map (Equiv.sumAssoc D X Y).toEmbedding)) := by
  obtain ⟨v,hv⟩ := h
  refine ⟨join u v,fun f o => ?_⟩
  simp only [Part.allocate,stamp_on,alloc_side,hv]

theorem place (h : Links r p x) (e : D ↪ E) :
    Links r (p.place e)
      (x.map (Gate.map (Function.Embedding.sumMap e (Function.Embedding.refl _)))) := by
  obtain ⟨u,hu⟩ := h
  refine ⟨u,fun f o => ?_⟩
  rw [stamp_on]
  have he : side f o u ∘ Function.Embedding.sumMap e (Function.Embedding.refl _) =
      side (f ∘ e) o u := by funext i; cases i <;> rfl
  simp only [Part.place,he,hu]

theorem reverse (h : Links r p x) :
    Links r p.reverse (x.reverse.map Gate.inverse) := by
  obtain ⟨u,hu⟩ := h
  refine ⟨u,fun f o => ?_⟩
  simp only [Part.reverse,Plan.expand_flip,hu,stamp_adjoint]

theorem recovery {s t v w i j : ℕ} {a b c d : Program D} {u z : Procedure D}
    (xa : Visit i j a) (xb : Visit i j b) (xc : Visit i j c) (xd : Visit i j d)
    (l : Visit s v u.program) (k : Visit t w z.program)
    (hl : Links r p l.code) (hk : Links r q k.code) :
    Links r (Part.recovery xa.code xb.code xc.code xd.code p q)
      (Visit.recovery xa xb xc xd l k).code :=
  ((((((raw r xa.code).serial hl).serial (raw r xb.code)).serial hk.reverse).serial
    (raw r xc.code)).serial hl).finish xd.code

end Links

end CoulombDynamics.Partition.Macro
