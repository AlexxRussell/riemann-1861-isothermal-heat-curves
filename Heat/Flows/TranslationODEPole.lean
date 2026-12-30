module

public import Heat.Flows.TranslationODETaylor

@[expose] public section

noncomputable section
namespace Heat.Flows

namespace TranslationODE
open Speed
variable {K : Type*} [Field K]
    {D : Derivation ℤ K K} {x y z w a b c d e f g k l m p q u v t h : K}

lemma scaled (h : Reg D p (x*u) a) (hp : D p = 1)
    (hk : D k = 0) (he : p * D x = k*x) :
    Reg D p (x*p*D u) (-(k*a)) := by
  obtain ⟨_,hd⟩ := reg_derivative h hp
  have hz := hd.erase.sub ((Reg.basic hk).mul h)
  rw [show p*D (x*u)-k*(x*u) = x*p*D u by
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]; linear_combination u*he,zero_sub] at hz
  exact hz

lemma more (hp : D p = 1) (he : p*D x = k*x) :
    p*D (x*p) = (k+1)*(x*p) := by
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,hp]
  linear_combination p*he

lemma pole (h : Balance D c u) (hc : D c = 0) (hp : D p = 1) (hx : Reg D p x b)
    (hr : Reg D p (x*u) a) (hk : D k = 0) (he : p * D x = k*x) [CharZero K] :
    k*(2*k+1)*(3*k+2)*a^3 = 0 := by
  have hv := scaled hr hp hk he
  have hw := scaled (k := k+1) hv hp (by rw [map_add,hk,D.map_one_eq_zero,zero_add]) (more hp he)
  have hz := scaled (k := k+1+1) hw hp (by rw [map_add,map_add,hk,D.map_one_eq_zero,zero_add,zero_add])
    (more hp (more hp he))
  have hn := (hx.mul (Reg.basic hc)).erase
  have hm := hr.erase
  have h₂ := Reg.two D p
  have h₄ := Reg.basic (d_four D) (u := p)
  have h₆ := Reg.basic (show D 6 = 0 by simpa using D.map_natCast 6) (u := p)
  have hs := (((((hr.sq.mul hz).add
    (((((h₄.mul hv).sub (h₄.mul hn)).sub (h₂.mul hm)).mul hr).mul hw)).add
    ((hv.sub (h₂.mul hn)).mul (hv.sub hn).sq)).sub
    (((h₄.mul hm).mul hv).mul hv)).add (((h₆.mul hn).mul hm).mul hv)).sub
      ((h₂.mul hn.sq).mul hm)
  have hh := hs.vanish hp (by linear_combination x^3*p^3 * h.expanded hc)
  linear_combination -hh

end TranslationODE
end Heat.Flows
