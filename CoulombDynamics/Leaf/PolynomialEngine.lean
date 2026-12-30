module

public import CoulombDynamics.Leaf.PolynomialWalk

/-!
# Polynomial costs of the query engine

The bounds apply to the decoded formulas for both kinds of storage.
A local interval uses a direct multiplexer on at most its capacity.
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

def formula_constantCost {H : X → ℕ}
    (hH : BoundedBy K H) :
    BoundedBy K (fun x => Formula.constantCost (H x)) :=
  add (mul (const 5) (add hH (const 2))) (const 18)

def branch_physicalCost {H : X → ℕ}
    (hH : BoundedBy K H) :
    BoundedBy K (fun x => Branch.physicalCost (H x)) :=
  formula_constantCost (add (const 64) (mul (const 8) hH))

def payload_metadataCost {b w a : X → ℕ}
    (hb : BoundedBy K b) (hw : BoundedBy K w) (ha : BoundedBy K a) :
    BoundedBy K (fun x => Payload.metadataCost (b x) (w x) (a x)) :=
  add (add (add (mul (const 8) ha) (mul (const 8) (formula_wordCost hw ha))) (mul (const 4) hb))
    (const 80)

def request_Encoded_selector {q b : X → ℕ}
    (hq : BoundedBy K q) (hb : BoundedBy K b) :
    BoundedBy K (fun x => Request.Encoded.selector (q x) (b x)) :=
  add (add (mul (const 2) hb) (mul (const 2) (add hq (const 2)))) (const 7)

def request_Encoded_under {q b d : X → ℕ}
    (hq : BoundedBy K q) (hb : BoundedBy K b) (hd : BoundedBy K d) :
    BoundedBy K (fun x => Request.Encoded.under (q x) (b x) (d x)) :=
  add (const 1) (mul (add hq (const 1)) (add (add (add (add (add (add (add hq (const 1)) (const 1))
    (request_Encoded_selector hq hb)) (const 3)) hd) (const 3)) (const 3)))

def request_Encoded_indexCost {q b : X → ℕ}
    (hq : BoundedBy K q) (hb : BoundedBy K b) :
    BoundedBy K (fun x => Request.Encoded.indexCost (q x) (b x)) :=
  add (add (mul (const 2) (add (add hb (add (const 1) (mul (add hq (const 1)) (add hb (const 1)))))
    (const 1))) (mul (const 2) hb)) (const 4)

def request_Encoded_sortedCost {q b : X → ℕ}
    (hq : BoundedBy K q) (hb : BoundedBy K b) :
    BoundedBy K (fun x => Request.Encoded.sortedCost (q x) (b x)) :=
  request_Encoded_under hq hb (request_Encoded_under hq hb (add (add (const 1) (add (add
    (request_Encoded_indexCost hq hb) (request_Encoded_indexCost hq hb)) (const 3))) (const 3)))

def formula_NatField_tableCost {n a b : X → ℕ}
    (hn : BoundedBy K n) (ha : BoundedBy K a) (hb : BoundedBy K b) :
    BoundedBy K (fun x => Formula.NatField.tableCost (n x) (a x) (b x)) :=
  add (const 1) (mul hn (add (add (add (add (mul (const 2) ha) (mul (const 2) (add hn (const 1))))
    (const 5)) hb) (const 2)))

def formula_NatField_exponentCost {n a b : X → ℕ}
    (hn : BoundedBy K n) (ha : BoundedBy K a) (hb : BoundedBy K b) :
    BoundedBy K (fun x => Formula.NatField.exponentCost (n x) (a x) (b x)) :=
  formula_NatField_tableCost hn ha (add (const 1) (mul hn (add hb (const 1))))

def request_Encoded_variablePower {q b : X → ℕ}
    (hq : BoundedBy K q) (hb : BoundedBy K b) :
    BoundedBy K (fun x => Request.Encoded.variablePower (q x) (b x)) :=
  formula_NatField_exponentCost (add hq (const 2)) (request_Encoded_selector hq hb) hb

def request_Encoded_testCost {q b : X → ℕ}
    (hq : BoundedBy K q) (hb : BoundedBy K b) :
    BoundedBy K (fun x => Request.Encoded.testCost (q x) (b x)) :=
  add (add (add (add (request_Encoded_sortedCost hq hb) (mul (const 4)
    (request_Encoded_variablePower hq hb))) (mul (const 8) hb)) (mul (const 8) hq)) (const 60)

def request_Encoded_cardCost {q b : X → ℕ}
    (hq : BoundedBy K q) (hb : BoundedBy K b) :
    BoundedBy K (fun x => Request.Encoded.cardCost (q x) (b x)) :=
  add (add (add (request_Encoded_testCost hq hb) (request_Encoded_selector hq hb)) (const 1))
    (const 2)

def tape_Parsed_requestCost {H q a b : X → ℕ}
    (hH : BoundedBy K H) (hq : BoundedBy K q) (ha : BoundedBy K a) (hb : BoundedBy K b) :
    BoundedBy K (fun x => Tape.Parsed.requestCost (H x) (q x) (a x) (b x)) :=
  add (add (add (formula_wordCost hH ha) (formula_wordCost (mul hH (add hq (const 1))) ha)) (add
    (mul hH (add hq (const 1))) (const 1))) hb

def branch_loadCost {H q a : X → ℕ}
    (hH : BoundedBy K H) (hq : BoundedBy K q) (ha : BoundedBy K a) :
    BoundedBy K (fun x => Branch.loadCost (H x) (q x) (a x)) :=
  tape_Parsed_requestCost (branch_span hH) hq (const 1) ha

def branch_clockCost {d H : X → ℕ}
    (hd : BoundedBy K d) (hH : BoundedBy K H) :
    BoundedBy K (fun x => Branch.clockCost (d x) (H x)) :=
  add (mul (const 2) (add (formula_constantCost hH) (add (add (formula_constantCost hH) (add (add
    (add (formula_wordCost hd (const 1)) (const 1)) (formula_constantCost hd)) (const 2)))
    (const 2)))) (const 4)

def branch_argCost {H q b d R a c : X → ℕ}
    (hH : BoundedBy K H) (hq : BoundedBy K q) (hb : BoundedBy K b) (hd : BoundedBy K d)
    (hR : BoundedBy K R) (ha : BoundedBy K a) (hc : BoundedBy K c) :
    BoundedBy K (fun x => Branch.argCost (H x) (q x) (b x) (d x) (R x) (a x) (c x)) :=
  add (add (add (add (add (add (const 17) (tape_readCost (branch_span hH) (const 1)))
    (branch_physicalCost hH)) (payload_metadataCost hb hR hc)) (request_Encoded_cardCost hq
    (branch_loadCost hH hq ha))) hc) (branch_clockCost hd hH)

def request_Encoded_walkCost {q b : X → ℕ}
    (hq : BoundedBy K q) (hb : BoundedBy K b) :
    BoundedBy K (fun x => Request.Encoded.walkCost (q x) (b x)) :=
  add (add (add (add (add (add (mul (const 2) (add (request_Encoded_variablePower hq hb) (const 1)))
    (const 9)) (add (mul (const 2) (add (add (add hb (const 1)) (mul (const 4) (add (add (add hb
    (request_Encoded_variablePower hq hb)) (const 1)) (const 1)))) (const 18))) (const 9))) (add
    (mul (const 2) (add (add (add (add (mul (const 2) (add (add hq (const 1)) (const 1))) (const 1))
    (const 1)) (mul (const 4) (add (add (add (add (mul (const 2) (add (add hq (const 1)) (const 1)))
    (const 1)) (add (add hq (const 1)) (const 1))) (const 1)) (const 1)))) (const 18))) (const 9)))
    (const 13)) (mul (const 24) (request_Encoded_testCost hq hb))) (const 84)

def branch_bodyCost {H q b d s R a c J : X → ℕ}
    (hH : BoundedBy K H) (hq : BoundedBy K q) (hb : BoundedBy K b) (hd : BoundedBy K d)
    (hs : BoundedBy K s) (hR : BoundedBy K R) (ha : BoundedBy K a) (hc : BoundedBy K c)
    (hJ : BoundedBy K J) :
    BoundedBy K (fun x => Branch.bodyCost (H x) (q x) (b x) (d x) (s x) (R x) (a x) (c x) (J x)) :=
  add (add (add (walk_Survey_packetCost hq hJ (branch_span hH) hs (branch_argCost hH hq hb hd hR ha
    hc)) (request_Encoded_walkCost hq (branch_loadCost hH hq ha))) (mul (const 2)
    (formula_constantCost hH))) (const 24)

def payload_Loaded_readCost {H a : X → ℕ}
    (hH : BoundedBy K H) (ha : BoundedBy K a) :
    BoundedBy K (fun x => Payload.Loaded.readCost (H x) (a x)) :=
  add (add (add (mul (const 2) ha) (const 7)) (add (add (formula_wordCost hH ha) (add hH (const 1)))
    (const 2))) (const 3)

def branch_initCost {H c : X → ℕ}
    (hH : BoundedBy K H) (hc : BoundedBy K c) :
    BoundedBy K (fun x => Branch.initCost (H x) (c x)) :=
  add (add (payload_Loaded_readCost (branch_span hH) hc) (tape_readCost (branch_span hH) (const 1)))
    (const 1)

def formula_digitCost {w a : X → ℕ}
    (hw : BoundedBy K w) (ha : BoundedBy K a) :
    BoundedBy K (fun x => Formula.digitCost (w x) (a x)) :=
  add (add (mul (const 2) (add (add (mul (const 2) (add (add ha (add hw (const 1))) (const 1))) (mul
    (const 2) (const 3))) (const 4))) (mul (const 2) (const 2))) (const 5)

def tape_writeCost {H a b : X → ℕ}
    (hH : BoundedBy K H) (ha : BoundedBy K a) (hb : BoundedBy K b) :
    BoundedBy K (fun x => Tape.writeCost (H x) (a x) (b x)) :=
  add ha (formula_digitCost hH hb)

def branch_endCost {H l s : X → ℕ}
    (hH : BoundedBy K H) (hl : BoundedBy K l) (hs : BoundedBy K s) :
    BoundedBy K (fun x => Branch.endCost (H x) (l x) (s x)) :=
  add (add (add hl (const 1)) (tape_writeCost (branch_span hH) (const 1) (const 5)))
    (formula_wordCost hs (const 1))

def branch_driverCost {D H q b d s R a c l J : X → ℕ}
    (hD : BoundedBy K D) (hH : BoundedBy K H) (hq : BoundedBy K q) (hb : BoundedBy K b)
    (hd : BoundedBy K d) (hs : BoundedBy K s) (hR : BoundedBy K R) (ha : BoundedBy K a)
    (hc : BoundedBy K c) (hl : BoundedBy K l) (hJ : BoundedBy K J) :
    BoundedBy K (fun x => Branch.driverCost (D x) (H x) (q x) (b x) (d x) (s x) (R x) (a x) (c x)
      (l x) (J x)) :=
  timer_budget hD hq (branch_precision hH) (tape_readCost (branch_span hH) (const 1))
    (branch_bodyCost hH hq hb hd hs hR ha hc hJ) (branch_initCost hH hc) (branch_endCost hH hl hs)
    hs

def branch_WindowData_headerCost {R : X → ℕ}
    (hR : BoundedBy K R) :
    BoundedBy K (fun x => Branch.WindowData.headerCost (R x)) :=
  formula_wordCost hR (const 1)

def formula_Bus_selectCost {n a b d : X → ℕ}
    (hn : BoundedBy K n) (ha : BoundedBy K a) (hb : BoundedBy K b) (hd : BoundedBy K d) :
    BoundedBy K (fun x => Formula.Bus.selectCost (n x) (a x) (b x) (d x)) :=
  add (add (add (add (add (const 1) (mul hn (add (add ha (const 4)) (const 3)))) (const 4)) (add
    (add (const 1) (mul hn (add (add (add (add ha hb) (const 3)) (const 4)) (const 3)))) (const 4)))
    hd) (const 2)

def request_Encoded_activeCost {q b : X → ℕ}
    (hq : BoundedBy K q) (hb : BoundedBy K b) :
    BoundedBy K (fun x => Request.Encoded.activeCost (q x) (b x)) :=
  add (add (request_Encoded_testCost hq hb) (add (add (add hq (const 2)) (request_Encoded_selector
    hq hb)) (const 3))) (const 3)

def request_Encoded_hitCost {q b S : X → ℕ}
    (hq : BoundedBy K q) (hb : BoundedBy K b) (hS : BoundedBy K S) :
    BoundedBy K (fun x => Request.Encoded.hitCost (q x) (b x) (S x)) :=
  add (add (request_Encoded_activeCost hq hb) (add (add (mul (const 2) (request_Encoded_indexCost hq
    hb)) (mul (const 2) (add hS (const 1)))) (const 5))) (const 3)

def branch_WindowData_pickCost {H R q w : X → ℕ}
    (hH : BoundedBy K H) (hR : BoundedBy K R) (hq : BoundedBy K q) (hw : BoundedBy K w) :
    BoundedBy K (fun x => Branch.WindowData.pickCost (H x) (R x) (q x) (w x)) :=
  request_Encoded_hitCost hq (branch_loadCost hH hq (branch_WindowData_headerCost hR)) hw

def branch_WindowData_readCost {H R q w : X → ℕ}
    (hH : BoundedBy K H) (hR : BoundedBy K R) (hq : BoundedBy K q) (hw : BoundedBy K w) :
    BoundedBy K (fun x => Branch.WindowData.readCost (H x) (R x) (q x) (w x)) :=
  formula_Bus_selectCost hw (branch_WindowData_pickCost hH hR hq hw) (const 1) (const 1)

def payload_Loaded_writeCost {H a u : X → ℕ}
    (hH : BoundedBy K H) (ha : BoundedBy K a) (hu : BoundedBy K u) :
    BoundedBy K (fun x => Payload.Loaded.writeCost (H x) (a x) (u x)) :=
  add ha (formula_digitCost hH (add (add (add (mul (const 2) ha) (const 7)) (add (mul (const 2) (add
    (add hu (add hH (const 1))) (const 1))) (const 3))) (const 3)))

def branch_storeCost {H c : X → ℕ}
    (hH : BoundedBy K H) (hc : BoundedBy K c) :
    BoundedBy K (fun x => Branch.storeCost (H x) (c x)) :=
  payload_Loaded_writeCost (branch_span hH) hc (const 1)

def branch_WindowData_writeCost {H R q w : X → ℕ}
    (hH : BoundedBy K H) (hR : BoundedBy K R) (hq : BoundedBy K q) (hw : BoundedBy K w) :
    BoundedBy K (fun x => Branch.WindowData.writeCost (H x) (R x) (q x) (w x)) :=
  add (formula_Bus_selectCost (add hq (const 1)) (branch_WindowData_pickCost hH hR hq hw)
    (branch_storeCost hH (branch_WindowData_readCost hH hR hq hw)) (const 1)) (const 1)

def branch_WindowData_cost {D H q b d s R w J : X → ℕ}
    (hD : BoundedBy K D) (hH : BoundedBy K H) (hq : BoundedBy K q) (hb : BoundedBy K b)
    (hd : BoundedBy K d) (hs : BoundedBy K s) (hR : BoundedBy K R) (hw : BoundedBy K w)
    (hJ : BoundedBy K J) :
    BoundedBy K (fun x => Branch.WindowData.cost (D x) (H x) (q x) (b x) (d x) (s x) (R x) (w x)
      (J x)) :=
  branch_driverCost hD hH hq hb hd hs hR (branch_WindowData_headerCost hR)
    (branch_WindowData_readCost hH hR hq hw) (branch_WindowData_writeCost hH hR hq hw) hJ

end BoundedBy
end CoulombDynamics.Leaf
