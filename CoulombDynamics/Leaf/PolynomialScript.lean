module

public import CoulombDynamics.Leaf.Polynomial

/-!
# Polynomial costs of reversible script evaluation

One bound is retained for each layer of arithmetic, storage and control.
The timer combines these bounds without expanding its gate network.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator

open CoulombDynamics.Model CoulombDynamics.Frame
open scoped Classical


namespace BoundedBy

variable {X : Type*} {K : X → ℕ}

def script_wordLimit {k b : X → ℕ}
    (hk : BoundedBy K k) (hb : BoundedBy K b) :
    BoundedBy K (fun x => Script.wordLimit (k x) (b x)) :=
  mul (add (mul (add hk (const 1)) (add hb (const 1))) (const 1)) (add (mul (const 2) hb) (const 1))

def script_bill {n s u : X → ℕ}
    (hn : BoundedBy K n) (hs : BoundedBy K s) (hu : BoundedBy K u) :
    BoundedBy K (fun x => Script.bill (n x) (s x) (u x)) :=
  add (add (add (mul (const 102) (mul (const 192) (pow (add hn (const 1)) 2))) (mul (const 15) hs))
    (mul (const 2) hu)) (const 4540)

def script_width {k n b s u : X → ℕ}
    (hk : BoundedBy K k) (hn : BoundedBy K n) (hb : BoundedBy K b) (hs : BoundedBy K s)
    (hu : BoundedBy K u) :
    BoundedBy K (fun x => Script.width (k x) (n x) (b x) (s x) (u x)) :=
  add (add (script_wordLimit hk hb) (mul (add (mul (add hk (const 1)) (add hb (const 1))) (const 1))
    (add (script_bill hn hs hu) (const 4)))) (const 1)

def walk_Survey_choiceCost {q b : X → ℕ}
    (hq : BoundedBy K q) (hb : BoundedBy K b) :
    BoundedBy K (fun x => Walk.Survey.choiceCost (q x) (b x)) :=
  add (add (mul (const 2) hb) (mul (const 2) (add hq (const 1)))) (const 4)

def timer_updateCost {q b : X → ℕ}
    (hq : BoundedBy K q) (hb : BoundedBy K b) :
    BoundedBy K (fun x => Timer.updateCost (q x) (b x)) :=
  add (walk_Survey_choiceCost hq hb) (const 40)

def timer_width {q k a b t u s : X → ℕ}
    (hq : BoundedBy K q) (hk : BoundedBy K k) (ha : BoundedBy K a) (hb : BoundedBy K b)
    (ht : BoundedBy K t) (hu : BoundedBy K u) (hs : BoundedBy K s) :
    BoundedBy K (fun x => Timer.width (q x) (k x) (a x) (b x) (t x) (u x) (s x)) :=
  add (add (add (script_width hk hb hb hs hu) (mul (add hk (const 1)) (timer_updateCost hq ha)))
    (mul (add hk (const 1)) (add ht (const 1)))) (const 1)

def scheme_cost {n b t : X → ℕ}
    (hn : BoundedBy K n) (hb : BoundedBy K b) (ht : BoundedBy K t) :
    BoundedBy K (fun x => Scheme.cost (n x) (b x) (t x)) :=
  add (add (add (add (add (mul (const 9) ht) (mul (mul (const 6) hn) (add (add (const 6) hn)
    (const 3)))) (mul (const 54) (pow hn 2))) (mul (const 383) hn)) hb) (const 70)

def rawScheme_cost {n b t : X → ℕ}
    (hn : BoundedBy K n) (hb : BoundedBy K b) (ht : BoundedBy K t) :
    BoundedBy K (fun x => RawScheme.cost (n x) (b x) (t x)) :=
  scheme_cost hn hb (add ht (mul hn (add (add (mul (const 2) ht) (mul (const 2) hn)) (const 21))))

def arithmetic_cost {w : X → ℕ}
    (hw : BoundedBy K w) :
    BoundedBy K (fun x => Arithmetic.cost (w x)) :=
  mul (const 10000) (add (add (add (add (pow hw 4) (pow hw 3)) (pow hw 2)) hw) (const 1))

def expr_nodeCost {w t : X → ℕ}
    (hw : BoundedBy K w) (ht : BoundedBy K t) :
    BoundedBy K (fun x => Expr.nodeCost (w x) (t x)) :=
  add (add ht (arithmetic_cost hw)) (mul (const 4) (add hw (const 1)))

def expr_batchCost {j w t size : X → ℕ}
    (hj : BoundedBy K j) (hw : BoundedBy K w) (ht : BoundedBy K t) (hsize : BoundedBy K size) :
    BoundedBy K (fun x => Expr.batchCost (j x) (w x) (t x) (size x)) :=
  mul (mul hj (add (const 1) hw)) (add (add (add (add (mul hsize (expr_nodeCost hw ht)) (const 1))
    (add (const 1) hw)) (mul hj (add (const 1) hw))) (const 3))

def expr_machineCost {j w steps size : X → ℕ}
    (hj : BoundedBy K j) (hw : BoundedBy K w) (hsteps : BoundedBy K steps)
    (hsize : BoundedBy K size) :
    BoundedBy K (fun x => Expr.machineCost (j x) (w x) (steps x) (size x)) :=
  add (mul hj (add (const 1) hw)) (mul hsteps (add (expr_batchCost hj hw (add (const 1) hw) hsize)
    (mul hj (add (const 1) hw))))

def expr_programCost {j w t steps size : X → ℕ}
    (hj : BoundedBy K j) (hw : BoundedBy K w) (ht : BoundedBy K t) (hsteps : BoundedBy K steps)
    (hsize : BoundedBy K size) :
    BoundedBy K (fun x => Expr.programCost (j x) (w x) (t x) (steps x) (size x)) :=
  add (add (expr_batchCost hj hw ht (const 1)) (expr_machineCost hj hw hsteps hsize)) (mul hj (add
    (const 1) hw))

def script_cost {j w a n b : X → ℕ}
    (hj : BoundedBy K j) (hw : BoundedBy K w) (ha : BoundedBy K a) (hn : BoundedBy K n)
    (hb : BoundedBy K b) :
    BoundedBy K (fun x => Script.cost (j x) (w x) (a x) (n x) (b x)) :=
  expr_programCost (add hj (mul hn (const 6))) hw (add ha (add (const 1) hw)) hn (add (mul (const 2)
    hb) (const 1))

def script_outCost {j w a n b u : X → ℕ}
    (hj : BoundedBy K j) (hw : BoundedBy K w) (ha : BoundedBy K a) (hn : BoundedBy K n)
    (hb : BoundedBy K b) (hu : BoundedBy K u) :
    BoundedBy K (fun x => Script.outCost (j x) (w x) (a x) (n x) (b x) (u x)) :=
  add (add (script_cost hj hw ha hn hb) (mul hu (expr_nodeCost hw (add (const 1) hw)))) (mul (add hj
    (mul hn (const 6))) (add (const 1) hw))

def script_driverCost {d i w a n b s u : X → ℕ}
    (hd : BoundedBy K d) (hi : BoundedBy K i) (hw : BoundedBy K w) (ha : BoundedBy K a)
    (hn : BoundedBy K n) (hb : BoundedBy K b) (hs : BoundedBy K s) (hu : BoundedBy K u) :
    BoundedBy K (fun x => Script.driverCost (d x) (i x) (w x) (a x) (n x) (b x) (s x) (u x)) :=
  mul (add hd (const 1)) (add (add (add (add (script_outCost hi hw ha hn hb (add (script_bill hn hs
    hu) (const 4))) (const 1)) (add (const 1) hw)) hd) (const 3))

def script_checkedCost {d i w a n b s u : X → ℕ}
    (hd : BoundedBy K d) (hi : BoundedBy K i) (hw : BoundedBy K w) (ha : BoundedBy K a)
    (hn : BoundedBy K n) (hb : BoundedBy K b) (hs : BoundedBy K s) (hu : BoundedBy K u) :
    BoundedBy K (fun x => Script.checkedCost (d x) (i x) (w x) (a x) (n x) (b x) (s x) (u x)) :=
  rawScheme_cost hd hw (script_driverCost hd hi hw ha hn hb hs hu)

def timer_size {d q w b : X → ℕ}
    (hd : BoundedBy K d) (hq : BoundedBy K q) (hw : BoundedBy K w) (hb : BoundedBy K b) :
    BoundedBy K (fun x => Timer.size (d x) (q x) (w x) (b x)) :=
  expr_programCost (add hd (mul hq hq)) hw (add (add (pow hw 2) (mul (const 24) hw)) (const 3)) hq
    (timer_updateCost hq hb)

def timer_inputCost {d q w b t : X → ℕ}
    (hd : BoundedBy K d) (hq : BoundedBy K q) (hw : BoundedBy K w) (hb : BoundedBy K b)
    (ht : BoundedBy K t) :
    BoundedBy K (fun x => Timer.inputCost (d x) (q x) (w x) (b x) (t x)) :=
  add (add (timer_size hd hq hw hb) (mul ht (expr_nodeCost hw (add (const 1) hw)))) (mul (add hd
    (mul hq hq)) (add (const 1) hw))

def timer_budget {d q k a b t u s : X → ℕ}
    (hd : BoundedBy K d) (hq : BoundedBy K q) (hk : BoundedBy K k) (ha : BoundedBy K a)
    (hb : BoundedBy K b) (ht : BoundedBy K t) (hu : BoundedBy K u) (hs : BoundedBy K s) :
    BoundedBy K (fun x => Timer.budget (d x) (q x) (k x) (a x) (b x) (t x) (u x) (s x)) :=
  script_checkedCost hd (add (add hd (mul hq hq)) (reg hq)) (timer_width hq hk ha hb ht hu hs)
    (timer_inputCost hd hq (timer_width hq hk ha hb ht hu hs) ha (add ht (const 1))) hb hb hs hu

def branch_span {H : X → ℕ}
    (hH : BoundedBy K H) :
    BoundedBy K (fun x => Branch.span (H x)) :=
  add (const 16) (mul (const 5) hH)

def branch_precision {H : X → ℕ}
    (hH : BoundedBy K H) :
    BoundedBy K (fun x => Branch.precision (H x)) :=
  add (const 8) (mul (const 4) (branch_span hH))

def formula_wordCost {w a : X → ℕ}
    (hw : BoundedBy K w) (ha : BoundedBy K a) :
    BoundedBy K (fun x => Formula.wordCost (w x) (a x)) :=
  add (const 1) (mul hw (add (add (add (add ha (const 5)) (add hw (const 1))) (const 1)) (const 1)))

def tape_readCost {H a : X → ℕ}
    (hH : BoundedBy K H) (ha : BoundedBy K a) :
    BoundedBy K (fun x => Tape.readCost (H x) (a x)) :=
  add (add (formula_wordCost hH ha) ha) (const 12)

end BoundedBy
end CoulombDynamics.Leaf
