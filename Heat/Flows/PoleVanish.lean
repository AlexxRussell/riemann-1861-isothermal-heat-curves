module

public import Heat.Flows.PoleSingular

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Moving
variable {K : Type*} [Field K]
open Speed


namespace Shear
open Developable Developable.Principal


namespace Proportion

open TranslationODE


namespace Pole
variable {P : Model K} {δ : Derivation ℤ K K}
    {p x y u v k a b c d f g s q w t : K}

lemma quadratic (hp : δ p = 1) (ha : δ a = 0) (hb : δ b = 0)
    (hc : δ c = 0) : δ (δ (δ (a+p*(b+p*c)))) = 0 := by
  simp [Derivation.leibniz,smul_eq_mul,hp,ha,hb,hc]

lemma cubic (hp : δ p = 1) (ha : δ a = 0) (hb : δ b = 0) (hc : δ c = 0)
    (hd : δ d = 0) : Quartic δ (a+p*(b+p*(c+p*d))) := by
  unfold Quartic
  simp [Derivation.leibniz,smul_eq_mul,hp,ha,hb,hc,hd]

end Pole
end Proportion
end Shear
end Moving
end Heat.Flows
