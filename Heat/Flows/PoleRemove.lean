module

public import Heat.Flows.PoleVanish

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

variable [CharZero K]

lemma remove (h : Equations P) (hp : P.δ p = 1) (ht : P.T p = 0) (hy : P.T y = 0)
    (hb : RegularBalance P y) (hd : Quartic P.δ (p^2*y)) :
    ∃ c d f, P.δ c = 0 ∧ P.δ d = 0 ∧ P.δ f = 0 ∧ y = c+p*(d+p*f) := by
  have hn : p ≠ 0 := by
    intro hz
    rw [hz,map_zero] at hp
    exact zero_ne_one hp
  obtain ⟨a,b,c,d,f,ha,hk,hc,he,hf,hw⟩ := expansion hp hd
  have hr : Reg P.δ p (d+p*f) d := by
    simpa only [add_zero] using (Reg.basic he).add ((Reg.basic hf).erase (u := p))
  have hu : Reg P.δ p (c+p*(d+p*f)) c := by
    simpa only [add_zero] using (Reg.basic hc).add hr.erase
  have hv : Reg P.δ p (b+p*(c+p*(d+p*f))) b := by
    simpa only [add_zero] using (Reg.basic hk).add hu.erase
  have hz : Reg P.δ p (p^2*y) a := by
    rw [hw]
    simpa only [add_zero] using (Reg.basic ha).add hv.erase
  rw [double h hp ht hy hb hd hz,zero_add,pow_two,mul_assoc] at hw
  have h₀ := mul_left_cancel₀ hn hw
  have h₁ := cubic hp hk hc he hf
  rw [← h₀] at hv h₁
  rw [simple h hp ht hy hb h₁ hv,zero_add] at h₀
  exact ⟨c,d,f,hc,he,hf,mul_left_cancel₀ hn h₀⟩

end Pole
end Proportion
end Shear
end Moving
end Heat.Flows
