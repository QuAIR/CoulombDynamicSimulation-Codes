module

public import CoulombDynamics.Uniform.Rotation.Pack

/-!
# Rendering exactly one fetched source word

The two fields are evaluated by a postorder interpreter. The width
bound includes the numerator shift before each division. The prefix
bound applies also while the two operands of a product are live.
-/

@[expose] public section
namespace CoulombDynamics.Uniform.Rotation.Interpreter

open Formula

variable {W : Type} {b w : ℕ}

def execute (f : Formula) : Fraction :=
  (f.emit.foldl step []).headD (.literal 0)

def fixed (f : Formula) (k : ℕ) : ℤ :=
  let x := execute f
  x.num*2^k / x.den

def render (b : ℕ) (s : Source W) : Entry W b :=
  let mass := fixed s.2.mass (bits (b+1))
  let angle := fixed (angleScript b s.2.angle s.2.piScale) (b+4)
  (s.1,⟨⟨min mass.toNat (2^bits (b+1)),Nat.lt_succ_of_le (min_le_right _ _)⟩,
    ticks (b+4) angle⟩)

@[simp] theorem execute_eq (f : Formula) : execute f = f.eval := by
  rw [execute,(Formula.run f).1]
  rfl

@[simp] theorem fixed_eq (f : Formula) (k : ℕ) : fixed f k = toFixed f k := by
  rw [fixed,execute_eq]
  rfl

@[simp] theorem render_eq (b : ℕ) (s : Source W) : render b s = generate b s := by
  simp only [render,fixed_eq]
  rfl

structure SafeField (w : ℕ) (f : Formula) (k : ℕ) : Prop where
  steps : f.emit.length ≤ w
  stack : ∀ j, let t := (f.emit.take j).foldl step []
               small w t ∧ t.length ≤ w
  valid : (execute f).Fits w
  shifted : ((execute f).num*2^k).natAbs ≤ 2^w

theorem safeField {k : ℕ} {f : Formula} (h : f.cost+k ≤ w) : SafeField w f k := by
  have hc : f.cost ≤ w := by omega
  refine ⟨f.length_emit.trans hc,?_,by rw [execute_eq]; exact f.fits.mono hc,?_⟩
  · intro j
    exact ⟨fun u hu => ((Formula.run f).2.2 j).1 u hu |>.mono hc,
      ((Formula.run f).2.2 j).2.trans hc⟩
  rw [execute_eq]
  exact (numerator_size f k).trans (Nat.pow_le_pow_right (by decide) h)

def safeEntry (b w : ℕ) (s : Source W) : Prop :=
  let a := Script.budget b (4*w+8)
  SafeField a s.2.mass (bits (b+1)) ∧
    SafeField a (angleScript b s.2.angle s.2.piScale) (b+4)

theorem safe {s : Source W} (h : Admitted w s) (b : ℕ) : safeEntry b w s :=
  ⟨safeField (Script.within h.1 b).1,safeField (Script.within h.1 b).2⟩

def visits (b : ℕ) (s : Source W) :=
  s.2.mass.emit.length + (angleScript b s.2.angle s.2.piScale).emit.length

theorem visits_le {s : Source W} (h : Admitted w s) (b : ℕ) :
    visits b s ≤ 2*Script.budget b (4*w+8) := by
  rw [two_mul]
  exact Nat.add_le_add (safe h b).1.steps (safe h b).2.steps

theorem visits_sum {l : List (Source W)} (h : ∀ s ∈ l, Admitted w s) (b : ℕ) :
    (l.map (visits b)).sum ≤ l.length * (2*Script.budget b (4*w+8)) := by
  induction l with
  | nil => simp
  | cons s l ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm _ (2*_)]
    exact Nat.add_le_add (visits_le (h _ List.mem_cons_self) b)
      (ih (fun t ht => h t (List.mem_cons_of_mem _ ht)))

end CoulombDynamics.Uniform.Rotation.Interpreter
