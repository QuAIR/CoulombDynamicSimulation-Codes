module

public import CoulombDynamics.Partition.MarkedLine
public import CoulombDynamics.Partition.MacroStack
public import CoulombDynamics.Uniform.Stream.Port

/-!
# Paired gate and label dispatch at one numerical frame

A renderer is parameterized by the meaning of its calls for the proof.
The executable access method takes a numerical callback instead. Each
append examines one digit and forwards the request to at most one child.
-/

@[expose] public section
noncomputable section

namespace CoulombDynamics.Partition.Macro

open Execution CoulombDynamics.Uniform Stream.Cursor

variable {w : ℕ} {p q : Plan}

abbrev Images (w : ℕ) := Job → Stream (Note w)
abbrev Reader (w : ℕ) := Job → Bool → ℕ → Dispatch (Note w)

def face (b : Bool) (x : Stream (Note w)) : Stream (Note w) :=
  if b then x.reverse else x

def Reads (B : ℕ) (x : Reader w) (v : Images w) : Prop :=
  ∀ j b k, x j b k = dispatch B (face b (v j)) k

theorem flip_twice (a : Plan) : a.flip.flip = a := by
  induction a with
  | block x => simp only [Plan.flip,twice_adj]
  | call j b => cases b <;> rfl
  | append x y hx hy => rw [Plan.flip,Plan.flip,hx,hy]

def Match (B : ℕ) (x y : Reader w) (p : Plan) (k : ℕ) : Prop :=
  ∀ t ∈ p.select B k, x t.job t.rev t.pc = y t.job t.rev t.pc

theorem choose_branch {B : ℕ} {x y : Reader w} {a b c d : ℕ → Dispatch (Note w)}
    (hx : ∀ k, Match B x y p k → a k = b k)
    (hy : ∀ k, Match B x y q k → c k = d k)
    (k : ℕ) (h : Match B x y (.append p q) k) :
    Stream.Port.chain B a c k = Stream.Port.chain B b d k := by
  simp only [Match,Plan.select] at h
  simp only [Stream.Port.chain,descend]
  split_ifs at h ⊢ <;> first | rfl | rw [hx _ h] | rw [hy _ h]

structure Panel (w : ℕ) (p : Plan) where
  render : Images w → Stream (Note w)
  decode : ∀ v, (render v).map Note.line = p.expand (fun j => (v j).map Note.line)
  ask : ℕ → Reader w → Bool → ℕ → Dispatch (Note w)
  valid : ∀ B x v, Reads B x v → ∀ b k, ask B x b k = dispatch B (face b (render v)) k
  uses : ∀ B x y b k, Match B x y (p.orient b) k → ask B x b k = ask B y b k

namespace Panel

def block {s : Stream (Note w)} {t : Stream Line} (h : s.map Note.line = t) (a : Stream.Port s) :
    Panel w (.block t) where
  render _ := s
  decode _ := h
  ask B _ b k := a.ask B b k
  valid B _ _ _ b k := a.correct B b k
  uses _ _ _ _ _ _ := rfl

def empty (w : ℕ) : Panel w (.block (.leaf [])) :=
  block rfl (Stream.Port.leaf [])

def call (w : ℕ) (j : Job) : Panel w (.call j false) where
  render v := v j
  decode _ := rfl
  ask _ x b k := x j b k
  valid _ _ _ h b k := h j b k
  uses _ _ _ b k h := by cases b <;> exact h ⟨j,_,k⟩ rfl

def append (s : Panel w p) (t : Panel w q) : Panel w (.append p q) where
  render v := (s.render v).append (t.render v)
  decode v := by rw [Stream.map,s.decode,t.decode]; rfl
  ask B x b :=
    if b then Stream.Port.chain B (t.ask B x true) (s.ask B x true)
    else Stream.Port.chain B (s.ask B x false) (t.ask B x false)
  valid B x v h b k := by
    have hs (r : Bool) : s.ask B x r = dispatch B (face r (s.render v)) :=
      funext (s.valid B x v h r)
    have ht (r : Bool) : t.ask B x r = dispatch B (face r (t.render v)) :=
      funext (t.valid B x v h r)
    cases b <;> simp only [hs,ht] <;> rfl
  uses B x y b k h := by
    cases b
    · exact choose_branch (s.uses B x y false) (t.uses B x y false) k h
    exact choose_branch (t.uses B x y true) (s.uses B x y true) k h

def flip (s : Panel w p) : Panel w p.flip where
  render v := (s.render v).reverse.map Note.inverse
  decode v := by
    rw [Plan.expand_flip,← s.decode,adj,commute_reverse,twice_map,twice_map]
    rfl
  ask B x b k := (s.ask B x (!b) k).map Note.inverse
  valid B x v h b k := by
    rw [s.valid _ _ v h]
    cases b <;> simp only [face,Bool.not_false,Bool.not_true,Bool.false_eq_true,
      ite_false,ite_true,commute_reverse,twice_reverse,dispatch_map]
  uses B x y b k h := by
    apply congrArg (Dispatch.map Note.inverse)
    apply s.uses
    cases b
    · exact h
    change Match B x y p.flip.flip k at h
    rw [flip_twice] at h
    exact h

end Panel

/-- Instantiate each child at depth d only when asked for it. -/
def compose {layer : ℕ → Job → Plan} (labels : ∀ d j, Panel w (layer d j)) :
    ℕ → Images w
  | 0, _ => .leaf []
  | d+1, j => (labels d j).render (compose labels d)

def read {layer : ℕ → Job → Plan} (labels : ∀ d j, Panel w (layer d j)) (B : ℕ) :
    ℕ → Reader w
  | 0, _, _, k => dispatch B (.leaf []) k
  | d+1, j, b, k => (labels d j).ask B (read labels B d) b k

theorem compose_decode {layer : ℕ → Job → Plan} (labels : ∀ d j, Panel w (layer d j))
    (d : ℕ) (j : Job) : (compose labels d j).map Note.line = tree layer d j := by
  induction d generalizing j with
  | zero => rfl
  | succ d ih =>
    rw [compose,Panel.decode,tree]
    exact congrArg (fun f => (layer d j).expand f) (funext ih)

theorem read_valid {layer : ℕ → Job → Plan} (labels : ∀ d j, Panel w (layer d j))
    (B d : ℕ) : Reads B (read labels B d) (compose labels d) := by
  induction d with
  | zero =>
    intro j b k
    cases b <;> rfl
  | succ d ih =>
    intro j b k
    exact (labels d j).valid B _ _ ih b k

def returnLabels {layer : ℕ → Job → Plan} (labels : ∀ d j, Panel w (layer d j))
    (B : ℕ) (frames : List Frame) : Dispatch (Note w) :=
  frames.foldr (fun f y =>
    (labels f.level f.request.job).ask B (fun _ _ _ => y) f.request.rev f.request.pc) close

theorem returnLabels_eq {layer : ℕ → Job → Plan} (labels : ∀ d j, Panel w (layer d j))
    (B d : ℕ) (t : Ticket) :
    returnLabels labels B (descendPath layer B d t) = read labels B d t.job t.rev t.pc := by
  induction d generalizing t with
  | zero =>
    rw [read,dispatch]
    split <;> rfl
  | succ d ih =>
    rw [read,descendPath,returnLabels,List.foldr_cons]
    apply Panel.uses
    intro q hq
    rw [show ((layer d t.job).orient t.rev).select B t.pc = some q from hq]
    exact ih q

/-- The tagged port consumes exactly the same numerical stack as the
gate-only port. Each saved frame contributes a single return step. -/
def atRoot {layer : ℕ → Job → Plan} (labels : ∀ d j, Panel w (layer d j))
    (d : ℕ) (j : Job) : Stream.Port (compose labels d j) where
  ask B b k := returnLabels labels B (descendPath layer B d ⟨j,b,k⟩)
  correct B b k := (returnLabels_eq labels B d ⟨j,b,k⟩).trans (read_valid labels B d j b k)

end CoulombDynamics.Partition.Macro
