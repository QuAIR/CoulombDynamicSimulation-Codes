module

public import CoulombDynamics.Partition.MacroBounds

/-!
# Four-word call records and the fixed three-call selector

A branch has only two possible shapes. Its bit and its three
destination records determine the entire control transfer in either
direction. Unselected destinations are covered by the same bounds.
-/

@[expose] public section
namespace CoulombDynamics.Partition.Macro.Selector

variable {b : ℕ}

abbrev AddressWords (b : ℕ) := Field b × Field b × Field b × Field b
abbrev Choice (b : ℕ) := Option (AddressWords b × AddressWords b × AddressWords b)

def addressWords (b : ℕ) (j : Job) : AddressWords b :=
  (word b j.warm,word b j.slots,word b j.data,word b j.scratch)

def destination (p : AddressWords b) : Job :=
  ⟨p.1.val,p.2.1.val,p.2.2.1.val,p.2.2.2.val⟩

theorem destination_eq {j : Job} (h : Fits b j) :
    destination (addressWords b j) = j := by
  simp only [addressWords,destination,word,Nat.mod_eq_of_lt h.1,Nat.mod_eq_of_lt h.2.1,
    Nat.mod_eq_of_lt h.2.2.1,Nat.mod_eq_of_lt h.2.2.2]

def jobs : Selector → List Job
  | .segment => []
  | .jump j _ => [j]
  | .fork s t => jobs s ++ jobs t

theorem jobs_triple (x y z : Job) : (triple x y z).jobs = [x,y,z] := rfl

def save (b : ℕ) (s : Selector) : Choice b :=
  match s.jobs with
  | [x,y,z] => some (addressWords b x,addressWords b y,addressWords b z)
  | _ => none

def recover : Choice b → Selector
  | none => .segment
  | some (x,y,z) => triple (destination x) (destination y) (destination z)

theorem recover_triple (x y z : Job) (h : (triple x y z).All (Fits b)) :
    recover (save b (triple x y z)) = triple x y z := by
  simp only [triple,invoke,flip,All,true_and,and_true] at h
  rw [save,jobs_triple]
  change triple (destination (addressWords b x)) (destination (addressWords b y))
    (destination (addressWords b z)) = _
  rw [destination_eq h.1.1,destination_eq h.1.2,destination_eq h.2]

theorem choice_card (b : ℕ) : Fintype.card (Choice b) ≤ 2^(12*b+1) := by
  simp only [Choice,AddressWords,Field,Fintype.card_option,Fintype.card_prod,Fintype.card_fin]
  repeat rw [← pow_add]
  rw [pow_succ]
  have he : b+(b+(b+b))+(b+(b+(b+b))+(b+(b+(b+b)))) = 12*b := by omega
  rw [he]
  have := Nat.two_pow_pos (12*b)
  omega

end CoulombDynamics.Partition.Macro.Selector