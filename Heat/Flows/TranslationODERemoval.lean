module

public import Heat.Flows.TranslationODEPole

@[expose] public section

noncomputable section
namespace Heat.Flows

namespace TranslationODE
open Speed
variable {K : Type*} [Field K] [CharZero K]
    {D : Derivation ℤ K K} {x y z w a b c d e f g k l m p q u v t h : K}

lemma successively (h : Balance D c u) (hc : D c = 0) (hp : D p = 1)
    (he : D (D (D (D (p^2*u)))) = 0) : D (D u) = 0 := by
  have hn : p ≠ 0 := by rintro rfl; rw [map_zero] at hp; exact zero_ne_one hp
  obtain ⟨a,b,d,e,ha,hb,hd,hf,hu⟩ := taylor hp he
  have hr : Reg D p p 0 := Reg.param
  have hw : Reg D p (d+p*e) d := by
    simpa only [add_zero] using (Reg.basic hd).add ((Reg.basic hf).erase (u := p))
  have hv : Reg D p (b+p*(d+p*e)) b := by
    simpa only [add_zero] using (Reg.basic hb).add hw.erase
  have hz : Reg D p (p^2*u) a := by
    rw [hu]
    simpa only [add_zero] using (Reg.basic ha).add hv.erase
  have hx : a = 0 := by
    have hh := pole h hc hp hr.sq hz (d_two D) (by rw [d_sq,hp]; ring)
    by_contra hn'
    exact (mul_ne_zero (by norm_num) (pow_ne_zero 3 hn')) hh
  have h₁ : p*u = b+p*(d+p*e) := by
    rw [hx,zero_add,pow_two,mul_assoc] at hu
    exact mul_left_cancel₀ hn hu
  rw [← h₁] at hv
  have hy : b = 0 := by
    have hh := pole h hc hp hr hv D.map_one_eq_zero (by rw [hp]; ring)
    by_contra hn'
    exact (mul_ne_zero (by norm_num) (pow_ne_zero 3 hn')) hh
  rw [hy,zero_add] at h₁
  rw [mul_left_cancel₀ hn h₁]
  simp only [map_add,Derivation.leibniz,smul_eq_mul,hd,hp,hf,mul_zero,
    mul_one,zero_add]

end TranslationODE
end Heat.Flows
