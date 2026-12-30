module

public import CoulombDynamics.Partition.LeafRates
public import CoulombDynamics.Partition.RatesPoly

/-!
# Fixed polynomial for all small-group operations in a level
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.Window.LeafTransfer

open Execution ColorWord Overhead RatesPoly

def budget (leaf : Overhead) : Overhead :=
  let k := 2 * input
  let t := RatesPoly.transfer k k record
  2 * (2*keys input + 2*input + 4*(1+width)*t) + width*record + leaf + 4

variable {S H Q w m g : ℕ}

theorem price_mono {a b c d e u a' b' c' d' e' u' : ℕ}
    (ha : a ≤ a') (hb : b ≤ b') (hc : c ≤ c') (hd : d ≤ d') (he : e ≤ e') (hu : u ≤ u') :
    price a b c d e u ≤ price a' b' c' d' e' u' := by
  unfold price stagePrice
  gcongr

theorem rate_le (leaf : Overhead) (hQ : 4 ≤ Q) (hq : Q ≤ H) (hw : w ≤ H)
    (hs : S < 2^w) (hl : leafWidth Q < 2^w) (hm : m ≤ 2^H) (hg : g ≤ 2^H) :
    rate S Q w m g (leaf H) ≤ budget leaf H := by
  have hk : levels S Q ≤ (2*input : Overhead) H :=
    (Transit.dual_bound S (leafWidth Q) hs hl).trans (Nat.mul_le_mul_left _ hw)
  have hd : Fintype.card (Row w m g) ≤ record H := Transit.row_le hw hm hg
  exact price_mono (keys_bound (w := input) (H := H) hw)
    (transfer_bound hk (show 2*w ≤ (2*input : Overhead) H from Nat.mul_le_mul_left _ hw) hd)
    hw (width_bound hQ hq) hd (le_refl (leaf H))

end CoulombDynamics.Partition.Window.LeafTransfer