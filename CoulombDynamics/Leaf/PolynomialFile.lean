module

public import CoulombDynamics.Leaf.FileWork
public import CoulombDynamics.Leaf.PolynomialScript

/-!
# Polynomial cost of storing and replaying the path evaluator

All syntax, table access, stack transfers and circuit size bounds
are controlled by a fixed polynomial in the input budget.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf.BoundedBy

open Matrix
open scoped Matrix.Norms.L2Operator

open CoulombDynamics.Leaf.Timer

variable {X : Type*} {K : X → ℕ}

def expr_work {w t k : X → ℕ}
    (hw : BoundedBy K w) (ht : BoundedBy K t) (hk : BoundedBy K k) :
    BoundedBy K (fun x => Expr.workBound (w x) (t x) (k x)) :=
  mul hk (add (const 1) (mul (const 2) (mul hk (add (expr_nodeCost hw ht) (const 1)))))

def sheet_work {n m k w t : X → ℕ}
    (hn : BoundedBy K n) (hm : BoundedBy K m) (hk : BoundedBy K k) (hw : BoundedBy K w)
    (ht : BoundedBy K t) :
    BoundedBy K (fun x => Expr.Sheet.workBound (n x) (m x) (k x) (w x) (t x)) :=
  mul hm (add (add (add (const 1) hm) (mul hk hn)) (expr_work hw ht hk))

def image_work {n j k w : X → ℕ}
    (hn : BoundedBy K n) (hj : BoundedBy K j) (hk : BoundedBy K k) (hw : BoundedBy K w) :
    BoundedBy K (fun x => Expr.Image.workBound (n x) (j x) (k x) (w x)) :=
  mul (add (const 1) hw) (sheet_work hn (mul hj hn) hk hw (add (const 1) hw))

def page_space {n m k : X → ℕ}
    (hn : BoundedBy K n) (hm : BoundedBy K m) (hk : BoundedBy K k) :
    BoundedBy K (fun x => Expr.Page.spaceBound (n x) (m x) (k x)) :=
  mul (mul hm (add hk (const 1))) (add (add (const 4) hn) hk)

def file_clk {d q : X → ℕ}
    (hd : BoundedBy K d) (hq : BoundedBy K q) :
    BoundedBy K (fun x => File.clk (d x) (q x)) :=
  add hd (mul hq hq)

def file_start {d q : X → ℕ}
    (hd : BoundedBy K d) (hq : BoundedBy K q) :
    BoundedBy K (fun x => File.startSize (d x) (q x)) :=
  add (file_clk hd hq) (reg hq)

def file_regs {d q b : X → ℕ}
    (hd : BoundedBy K d) (hq : BoundedBy K q) (hb : BoundedBy K b) :
    BoundedBy K (fun x => File.regs (d x) (q x) (b x)) :=
  add (file_start hd hq) (mul hb (const 6))

def file_space {d q a b t u s : X → ℕ}
    (hd : BoundedBy K d) (hq : BoundedBy K q) (ha : BoundedBy K a) (hb : BoundedBy K b)
    (ht : BoundedBy K t) (hu : BoundedBy K u) (hs : BoundedBy K s) :
    BoundedBy K (fun x => File.spaceBound (d x) (q x) (a x) (b x) (t x) (u x) (s x)) :=
  let i := file_clk hd hq
  let j := file_regs hd hq hb
  add (add (add (add hb (page_space i (mul hq i) (timer_updateCost hq ha)))
    (page_space i (file_start hd hq) (add ht (const 1))))
    (page_space j (mul hb j) (add (mul (const 2) hb) (const 1))))
    (page_space j (add hd (const 3)) (add (script_bill hb hs hu) (const 4)))

def file_charge {d q b w c i p r : X → ℕ}
    (hd : BoundedBy K d) (hq : BoundedBy K q) (hb : BoundedBy K b) (hw : BoundedBy K w)
    (hc : BoundedBy K c) (hi : BoundedBy K i) (hp : BoundedBy K p) (hr : BoundedBy K r) :
    BoundedBy K (fun x => File.charge (d x) (q x) (b x) (w x) (c x) (i x) (p x) (r x)) :=
  add (mul (add hd (const 3)) (add
    (mul (mul (file_regs hd hq hb) (add (const 1) hw)) (add hc hi)) hp)) hr

def file_visits {d q a b t u s w : X → ℕ}
    (hd : BoundedBy K d) (hq : BoundedBy K q) (ha : BoundedBy K a) (hb : BoundedBy K b)
    (ht : BoundedBy K t) (hu : BoundedBy K u) (hs : BoundedBy K s) (hw : BoundedBy K w) :
    BoundedBy K (fun x => File.visitsBound (d x) (q x) (a x) (b x) (t x) (u x) (s x) (w x)) :=
  let i := file_clk hd hq
  let j := file_regs hd hq hb
  let z := add (const 1) hw
  file_charge hd hq hb hw (image_work i hq (timer_updateCost hq ha) hw)
    (sheet_work i (file_start hd hq) (add ht (const 1)) hw z)
    (image_work j hb (add (mul (const 2) hb) (const 1)) hw)
    (sheet_work j (add hd (const 3)) (add (script_bill hb hs hu) (const 4)) hw z)

def file_expense {d q k a b t u s : X → ℕ}
    (hd : BoundedBy K d) (hq : BoundedBy K q) (hk : BoundedBy K k) (ha : BoundedBy K a)
    (hb : BoundedBy K b) (ht : BoundedBy K t) (hu : BoundedBy K u) (hs : BoundedBy K s) :
    BoundedBy K (fun x => File.expense (d x) (q x) (k x) (a x) (b x) (t x) (u x) (s x)) :=
  add (add (file_space hd hq ha hb ht hu hs) (file_visits hd hq ha hb ht hu hs
    (timer_width hq hk ha hb ht hu hs))) (timer_budget hd hq hk ha hb ht hu hs)

end CoulombDynamics.Leaf.BoundedBy
