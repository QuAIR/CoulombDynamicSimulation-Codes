module

public import CoulombDynamics.Leaf.PolynomialScript

/-!
# Polynomial costs of local interactions and brackets

The walk estimates include nested selectors, frequency windows and
both directions of a bracket. The size of the transfer formula is a
fixed natural constant.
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

def walk_selectCost {n d b : X → ℕ}
    (hn : BoundedBy K n) (hd : BoundedBy K d) (hb : BoundedBy K b) :
    BoundedBy K (fun x => Walk.selectCost (n x) (d x) (b x)) :=
  mul hn (add (add (add hd (mul (const 24) hb)) (mul (const 24) hn)) (const 102))

def walk_Feed_readCost {H s a : X → ℕ}
    (hH : BoundedBy K H) (hs : BoundedBy K s) (ha : BoundedBy K a) :
    BoundedBy K (fun x => Walk.Feed.readCost (H x) (s x) (a x)) :=
  add (add (add (add (add (mul (const 2) (add (const 1) (mul hH (add (add (add (mul (const 2) (add
    (mul (const 2) hH) (const 16))) (mul (const 2) hH)) hH) (const 12))))) (const 3)) hH) (mul
    (const 2) hs)) (mul (const 2) ha)) (const 12)

def walk_Feed_runCost {H s a : X → ℕ}
    (hH : BoundedBy K H) (hs : BoundedBy K s) (ha : BoundedBy K a) :
    BoundedBy K (fun x => Walk.Feed.runCost (H x) (s x) (a x)) :=
  mul (add (walk_Feed_readCost hH hs ha) (const 1)) (const Attempt.template.width)

def walk_strikeCost {H s b : X → ℕ}
    (hH : BoundedBy K H) (hs : BoundedBy K s) (hb : BoundedBy K b) :
    BoundedBy K (fun x => Walk.strikeCost (H x) (s x) (b x)) :=
  add (add (mul (const 2) hb) (mul (const 2) (walk_Feed_runCost hH hs hb))) (const 12)

def walk_hitCost {H s b : X → ℕ}
    (hH : BoundedBy K H) (hs : BoundedBy K s) (hb : BoundedBy K b) :
    BoundedBy K (fun x => Walk.hitCost (H x) (s x) (b x)) :=
  add (add (add (walk_strikeCost hH hs (add (mul (const 4) hb) (const 10))) (const 13)) (mul
    (const 24) (add (mul (const 4) hb) (const 9)))) (const 84)

def walk_pairCost {q H s b : X → ℕ}
    (hq : BoundedBy K q) (hH : BoundedBy K H) (hs : BoundedBy K s) (hb : BoundedBy K b) :
    BoundedBy K (fun x => Walk.pairCost (q x) (H x) (s x) (b x)) :=
  walk_selectCost (walk_codeCount hq) (walk_selectCost (walk_codeCount hq) (walk_hitCost hH hs hb)
    hb) hb

def walk_factorCost {q : X → ℕ}
    (hq : BoundedBy K q) :
    BoundedBy K (fun x => Walk.factorCost (q x)) :=
  add (const 2) (mul hq (add (add (const 2) (mul (const 2) (add (add (mul (const 4) (add hq
    (const 1))) (const 2)) (const 2)))) (const 2)))

def formula_Flag_lookupCost {n a b : X → ℕ}
    (hn : BoundedBy K n) (ha : BoundedBy K a) (hb : BoundedBy K b) :
    BoundedBy K (fun x => Formula.Flag.lookupCost (n x) (a x) (b x)) :=
  add (add (const 1) (mul hn (add (add (add (add (add (add (mul (const 2) ha) (mul (const 2) (add hn
    (const 1)))) (const 5)) hb) (const 3)) (const 4)) (const 3)))) (const 4)

def walk_rowCost {q b : X → ℕ}
    (hq : BoundedBy K q) (hb : BoundedBy K b) :
    BoundedBy K (fun x => Walk.rowCost (q x) (b x)) :=
  add (mul (const 2) (add (add (mul (const 2) (add hb (const 4))) (mul (const 2) (add hq
    (const 2)))) (const 5))) (const 11)

def walk_wordTest {q b k : X → ℕ}
    (hq : BoundedBy K q) (hb : BoundedBy K b) (hk : BoundedBy K k) :
    BoundedBy K (fun x => Walk.wordTest (q x) (b x) (k x)) :=
  add (add (add (const 1) (mul hk (add (add (add (formula_Flag_lookupCost (walk_codeCount hq) hb hb)
    (formula_Flag_lookupCost (walk_codeCount hq) hb hb)) (const 3)) (const 3)))) (add (const 1) (mul
    (add hq (const 1)) (add (add (add (add (add (add (add hq (const 1)) (const 1)) hb) (const 3))
    (add (add (const 1) (mul hk (add (add (walk_rowCost hq hb) (const 4)) (const 3)))) (const 4)))
    (const 3)) (const 3))))) (const 3)

def walk_wordCost {q b : X → ℕ}
    (hq : BoundedBy K q) (hb : BoundedBy K b) :
    BoundedBy K (fun x => Walk.wordCost (q x) (b x)) :=
  add (add (add (add (mul (const 2) (walk_factorCost hq)) (const 9)) (const 13)) (mul (const 24)
    (walk_wordTest hq hb hq))) (const 84)

def walk_measureCost {q : X → ℕ}
    (hq : BoundedBy K q) :
    BoundedBy K (fun x => Walk.measureCost (q x)) :=
  add (const 1) (mul (pos hq) (const 14))

def walk_gapCost {q k r t : X → ℕ}
    (hq : BoundedBy K q) (hk : BoundedBy K k) (hr : BoundedBy K r) (ht : BoundedBy K t) :
    BoundedBy K (fun x => Walk.gapCost (q x) (k x) (r x) (t x)) :=
  add (add (add (add (mul (const 16) hk) (mul (const 16) hr)) (mul (const 2) ht)) (mul (const 10)
    (walk_measureCost hq))) (const 160)

def walk_Survey_bareCost {q H s b : X → ℕ}
    (hq : BoundedBy K q) (hH : BoundedBy K H) (hs : BoundedBy K s) (hb : BoundedBy K b) :
    BoundedBy K (fun x => Walk.Survey.bareCost (q x) (H x) (s x) (b x)) :=
  add (add (add (add (add (walk_pairCost hq hH hs (add hb (const 2))) (walk_wordCost hq hb))
    (walk_gapCost hq hb hb hb)) (const 13)) (mul (const 24) (add (add hb (const 3)) (const 3))))
    (const 84)

def walk_payCost {J b : X → ℕ}
    (hJ : BoundedBy K J) (hb : BoundedBy K b) :
    BoundedBy K (fun x => Walk.payCost (J x) (b x)) :=
  mul (const 16) (add (add (add (add (mul (const 2) (add hJ (const 1))) (const 1)) (add hJ
    (const 1))) hb) (const 4))

def walk_degreeCost {q d b : X → ℕ}
    (hq : BoundedBy K q) (hd : BoundedBy K d) (hb : BoundedBy K b) :
    BoundedBy K (fun x => Walk.degreeCost (q x) (d x) (b x)) :=
  add (add (walk_selectCost hq hd (add (add (mul (const 2) hb) (mul (const 2) (add hq (const 1))))
    (const 4))) (mul (const 2) (walk_payCost hq hb))) (const 9)

def formula_twoCost {J b : X → ℕ}
    (hJ : BoundedBy K J) (hb : BoundedBy K b) :
    BoundedBy K (fun x => Formula.twoCost (J x) (b x)) :=
  add (mul (const 2) (add (const 1) (mul hJ (add (add (add (mul (const 2) hb) (mul (const 2) hJ))
    hJ) (const 12))))) (const 4)

def formula_riseCost {J b : X → ℕ}
    (hJ : BoundedBy K J) (hb : BoundedBy K b) :
    BoundedBy K (fun x => Formula.riseCost (J x) (b x)) :=
  formula_twoCost hJ (add (add (mul (const 2) hb) (mul (const 2) hJ)) (const 13))

def formula_windowCost {J b : X → ℕ}
    (hJ : BoundedBy K J) (hb : BoundedBy K b) :
    BoundedBy K (fun x => Formula.windowCost (J x) (b x)) :=
  add (add (mul (const 3) hb) (mul (const 2) (formula_riseCost hJ hb))) (const 32)

def walk_Survey_step {q J H s b : X → ℕ}
    (hq : BoundedBy K q) (hJ : BoundedBy K J) (hH : BoundedBy K H) (hs : BoundedBy K s)
    (hb : BoundedBy K b) :
    BoundedBy K (fun x => Walk.Survey.step (q x) (J x) (H x) (s x) (b x)) :=
  add (add (add (add (mul (const 2) (walk_pairCost hq hH hs (formula_windowCost hJ hb))) (mul
    (const 4) (walk_gapCost hq hb (formula_windowCost hJ hb) (const 0)))) (mul (const 32) hb)) (mul
    (const 2) (walk_payCost hJ hb))) (const 160)

def walk_Survey_closed {q J H s b : X → ℕ}
    (hq : BoundedBy K q) (hJ : BoundedBy K J) (hH : BoundedBy K H) (hs : BoundedBy K s)
    (hb : BoundedBy K b) :
    BoundedBy K (fun x => Walk.Survey.closed (q x) (J x) (H x) (s x) (b x)) :=
  add (add (add (mul hq (walk_Survey_step hq hJ hH hs hb)) (walk_gapCost hq hb (formula_windowCost
    hJ hb) (const 0))) (mul (const 2) (walk_payCost hJ hb))) (const 9)

def walk_fixedCost {q b : X → ℕ}
    (hq : BoundedBy K q) (hb : BoundedBy K b) :
    BoundedBy K (fun x => Walk.fixedCost (q x) (b x)) :=
  add (add (add (walk_wordCost hq hb) (const 13)) (mul (const 24) (add (add hb (add hq (const 2)))
    (const 3)))) (const 84)

def walk_Survey_rotationCost {q J H s b : X → ℕ}
    (hq : BoundedBy K q) (hJ : BoundedBy K J) (hH : BoundedBy K H) (hs : BoundedBy K s)
    (hb : BoundedBy K b) :
    BoundedBy K (fun x => Walk.Survey.rotationCost (q x) (J x) (H x) (s x) (b x)) :=
  walk_degreeCost hq (add (add (add (walk_Survey_closed hq hJ hH hs hb) (walk_fixedCost hq hb)) (mul
    (const 2) (add (add (const 2) (mul hq (add hb (const 2)))) (const 1)))) (const 9)) hb

def walk_Survey_suffixCost {q J H s b : X → ℕ}
    (hq : BoundedBy K q) (hJ : BoundedBy K J) (hH : BoundedBy K H) (hs : BoundedBy K s)
    (hb : BoundedBy K b) :
    BoundedBy K (fun x => Walk.Survey.suffixCost (q x) (J x) (H x) (s x) (b x)) :=
  walk_selectCost hq (walk_Survey_closed hq hJ hH hs hb) (walk_Survey_choiceCost hq hb)

def walk_Survey_directionCost {q b : X → ℕ}
    (hq : BoundedBy K q) (hb : BoundedBy K b) :
    BoundedBy K (fun x => Walk.Survey.directionCost (q x) (b x)) :=
  formula_Flag_lookupCost hq (add (add (add hq (const 1)) (add (add (mul (const 2) (add hq
    (const 1))) (mul (const 2) (walk_Survey_choiceCost hq hb))) (const 7))) (const 1)) hb

def walk_Survey_insertCost {q J H s b : X → ℕ}
    (hq : BoundedBy K q) (hJ : BoundedBy K J) (hH : BoundedBy K H) (hs : BoundedBy K s)
    (hb : BoundedBy K b) :
    BoundedBy K (fun x => Walk.Survey.insertCost (q x) (J x) (H x) (s x) (b x)) :=
  add (add (add (mul (const 2) (walk_Survey_suffixCost hq hJ hH hs hb)) (mul (const 32)
    (walk_Survey_directionCost hq hb))) (mul (const 32) hb)) (const 300)

def walk_Survey_averageCost {q b : X → ℕ}
    (hq : BoundedBy K q) (hb : BoundedBy K b) :
    BoundedBy K (fun x => Walk.Survey.averageCost (q x) (b x)) :=
  add (add (add (mul (const 8) hb) (mul (const 2) (walk_payCost (add hq (const 1)) hb))) (mul
    (const 8) (add hq (const 3)))) (const 80)

def walk_Survey_roundCost {q J H s b : X → ℕ}
    (hq : BoundedBy K q) (hJ : BoundedBy K J) (hH : BoundedBy K H) (hs : BoundedBy K s)
    (hb : BoundedBy K b) :
    BoundedBy K (fun x => Walk.Survey.roundCost (q x) (J x) (H x) (s x) (b x)) :=
  add (walk_Survey_insertCost hq hJ hH hs hb) (walk_Survey_averageCost hq hb)

def walk_Survey_coreCost {q J H s b : X → ℕ}
    (hq : BoundedBy K q) (hJ : BoundedBy K J) (hH : BoundedBy K H) (hs : BoundedBy K s)
    (hb : BoundedBy K b) :
    BoundedBy K (fun x => Walk.Survey.coreCost (q x) (J x) (H x) (s x) (b x)) :=
  add (add (walk_Survey_suffixCost hq hJ hH hs hb) (mul hq (walk_Survey_roundCost hq hJ hH hs hb)))
    (walk_Survey_averageCost hq hb)

def walk_Survey_centralCost {q J H s b : X → ℕ}
    (hq : BoundedBy K q) (hJ : BoundedBy K J) (hH : BoundedBy K H) (hs : BoundedBy K s)
    (hb : BoundedBy K b) :
    BoundedBy K (fun x => Walk.Survey.centralCost (q x) (J x) (H x) (s x) (b x)) :=
  add (walk_degreeCost hq (add (walk_Survey_coreCost hq hJ hH hs hb) (walk_fixedCost hq hb)) hb)
    (walk_gapCost hq hb (add (const 2) (mul (const 2) (add hb (const 2)))) hb)

def walk_Survey_packetCost {q J H s b : X → ℕ}
    (hq : BoundedBy K q) (hJ : BoundedBy K J) (hH : BoundedBy K H) (hs : BoundedBy K s)
    (hb : BoundedBy K b) :
    BoundedBy K (fun x => Walk.Survey.packetCost (q x) (J x) (H x) (s x) (b x)) :=
  add (add (walk_Survey_bareCost hq hH hs hb) (walk_Survey_rotationCost hq hJ hH hs hb))
    (walk_Survey_centralCost hq hJ hH hs hb)

end BoundedBy
end CoulombDynamics.Leaf
