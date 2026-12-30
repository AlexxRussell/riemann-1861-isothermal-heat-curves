module

public import Heat.Flows.FlatFamily
public import Heat.Helmholtz.GramLift

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Reduced
open Heat.Helmholtz.Fiber.Order Bivariate

variable {p : Labels} {f g : germs p}


namespace Flat
variable {D L : Coeff p}

open FiniteHeat Heat.Helmholtz
variable {B U : Set Point} {a b : Scalar} {x : Point} {E : Point → Point → Prop} {I : Set ℝ}
    {A H : Labels → Point} {W V : Labels → Labels} {F G : Labels → ℝ} {ho : IsOpen B}

variable {t : ℝ} {C : Labels → Array4} {v : State} {d : Point} {M N : Law}


lemma resultant_ne {a b c u v : ℝ} (he : 0 < a*c-b^2) (hn : u ≠ 0 ∨ v ≠ 0) :
    c*u^2 - 2*b*u*v + a*v^2 ≠ 0 := by
  have hc : c ≠ 0 := by intro h;rw [h,mul_zero] at he;nlinarith
  by_cases hv : v = 0
  · simpa [hv] using mul_ne_zero hc (pow_ne_zero 2 (hn.resolve_right (not_not.mpr hv)))
  intro h
  have he' := mul_pos he (sq_pos_of_ne_zero hv)
  nlinarith [sq_nonneg (c*u-b*v),congrArg (fun x => c*x) h]

lemma symbol_ne {G A H : Point} {r : ℝ} (hg : G = A + r • H)
    (hn : H 2 ≠ 0) (hd : ¬ ∃ k : ℝ, G = k • H) :
    A 0 - A 2 * (H 0 / H 2) ≠ 0 ∨ 2*A 1 - A 2 * (2*H 1 / H 2) ≠ 0 := by
  by_contra! hh
  obtain ⟨h₁,h₂⟩ := hh
  field_simp at h₁ h₂
  apply hd
  refine ⟨A 2 / H 2 + r,?_⟩
  rw [hg]
  funext i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  fin_cases i
  · change A 0 + r * H 0 = _ * H 0
    field_simp
    linarith
  · change A 1 + r * H 1 = _ * H 1
    field_simp
    linarith
  · change A 2 + r * H 2 = _ * H 2
    field_simp

lemma resultant_formula {G A H : Point} {r : ℝ} (hg : G = A + r • H) (hn : H 2 ≠ 0)
    {u v : ℝ} (hu : u = A 0 - A 2 * (H 0 / H 2))
    (hv : v = 2*A 1 - A 2 * (2*H 1 / H 2)) :
    G 2 * (u^2 - u*v*(2*H 1 / H 2) + v^2*(H 0 / H 2)) =
      G 2*u^2 - 2*G 1*u*v + G 0*v^2 := by
  have h₁ : G 0 = u + G 2 * (H 0 / H 2) := by
    simp only [hg,hu,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    field_simp; ring
  have h₂ : 2*G 1 = v + G 2 * (2*H 1 / H 2) := by
    simp only [hg,hv,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    field_simp; ring
  rw [h₁,h₂]
  ring

lemma nonproportional (hr : regular a b x)
    (he : H p 0 * H p 2 ≤ (H p 1)^2) : ¬ ∃ k : ℝ, gram a b x = k • H p := by
  rintro ⟨k,hk⟩
  have hd := Fiber.gram_det hr
  simp only [hk,Pi.smul_apply,smul_eq_mul] at hd
  nlinarith [mul_le_mul_of_nonneg_left he (sq_nonneg k)]

lemma regular_symbol (h : LineChart B a b A H W V) (hx : x ∈ B)
    (hd : Analytic (normalized H V) (pair a b x))
    (hl : Analytic (evolution A W (normalized H V)) (pair a b x))
    (hn : H (pair a b x) 2 ≠ 0)
    (he : ¬ ∃ k : ℝ, gram a b x = k • H (pair a b x)) :
    RegularSymbol A H W V (pair a b x) := by
  obtain ⟨r,hg,_⟩ := h.image x hx
  obtain hne := resultant_ne (Fiber.gram_det (h.reg x hx)) (symbol_ne hg hn he)
  rw [← resultant_formula hg hn rfl rfl] at hne
  apply unit_of_ne
  simp only [Coeff.resultant,Law.coeff,germ_eq hd.a,germ_eq hd.b,germ_eq hl.a,germ_eq hl.b,
    map_add,map_sub,map_mul,map_pow,evaluate_at]
  exact right_ne_zero_of_mul hne

end Flat
end Reduced
end Heat.Flows
