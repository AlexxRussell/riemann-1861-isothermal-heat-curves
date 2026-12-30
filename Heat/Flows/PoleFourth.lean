module

public import Heat.Flows.PolePolynomial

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

def Quartic (δ : Derivation ℤ K K) (v : K) := δ (δ (δ (δ (δ v)))) = 0

lemma quartic (hp : δ p = 1) (ha : δ a = 0) :
    δ (δ (δ (δ (p^4*a)))) = 24*a := by
  simp only [show p^4 = p^2*p^2 by ring,Derivation.leibniz,smul_eq_mul,d_sq,
    map_add,map_zero,hp,ha,d_two,Derivation.map_one_eq_zero]
  ring

variable [CharZero K]

lemma expansion (hp : δ p = 1) (hx : Quartic δ x) :
    ∃ a b c d f, δ a = 0 ∧ δ b = 0 ∧ δ c = 0 ∧ δ d = 0 ∧ δ f = 0 ∧
      x = a+p*(b+p*(c+p*(d+p*f))) := by
  let f := δ (δ (δ (δ x)))/24
  have he : 24*f = δ (δ (δ (δ x))) := by unfold f; ring
  have hf : δ f = 0 := by
    have hl := congrArg δ he
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,
      show δ 24 = 0 by simpa using δ.map_natCast 24,mul_zero,add_zero] at hl
    exact (mul_eq_zero.mp (hl.trans hx)).resolve_left (by norm_num)
  have hi : δ (δ (δ (δ (x-p^4*f)))) = 0 := by
    rw [map_sub,map_sub,map_sub,map_sub,quartic hp hf,he,sub_self]
  obtain ⟨a,b,c,d,ha,hb,hc,hd,hl⟩ := taylor hp hi
  exact ⟨a,b,c,d,f,ha,hb,hc,hd,hf,by linear_combination hl⟩

lemma Quartic.poly (hx : Quartic δ x) (hp : δ p = 1) : Poly δ p x := by
  obtain ⟨a,b,c,d,f,ha,hb,hc,hd,hf,hl⟩ := expansion hp hx
  rw [hl]
  have ht := Poly.coord (δ := δ) (p := p)
  exact (Poly.const ha).add (ht.mul ((Poly.const hb).add (ht.mul
    ((Poly.const hc).add (ht.mul ((Poly.const hd).add (ht.mul (Poly.const hf))))))))


end Pole
end Proportion
end Shear
end Moving
end Heat.Flows
