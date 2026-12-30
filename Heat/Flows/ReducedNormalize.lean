module

public import Heat.Flows.ReducedLaw

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Reduced
open Heat.Helmholtz.Fiber.Order Bivariate

variable {p : Labels} {f g : germs p}

open FiniteHeat
variable {B U : Set Point} {a b : Scalar} {x : Point} {E : Point → Point → Prop} {I : Set ℝ}
    {A H : Labels → Point} {W V : Labels → Labels} {F G : Labels → ℝ} {ho : IsOpen B}

def normalized (H : Labels → Point) (V : Labels → Labels) : Law :=
  ⟨fun z => H z 0 / H z 2,fun z => 2*H z 1 / H z 2,
   fun z => V z 0 / H z 2,fun z => V z 1 / H z 2⟩

def evolution (A : Labels → Point) (W : Labels → Labels) (D : Law) : Law :=
  ⟨fun z => A z 0 - A z 2 * D.a z,fun z => 2*A z 1 - A z 2 * D.b z,
   fun z => W z 0 - A z 2 * D.c z,fun z => W z 1 - A z 2 * D.d z⟩

lemma analytic_normalized (h : AnalyticAt ℝ H p) (k : AnalyticAt ℝ V p) (hn : H p 2 ≠ 0) :
    Analytic (normalized H V) p := by
  have r := analyticAt_pi_iff.mp h
  have s := analyticAt_pi_iff.mp k
  exact ⟨(r 0).div (r 2) hn,((analyticAt_const (v := (2:ℝ))).mul (r 1)).div (r 2) hn,
    (s 0).div (r 2) hn,(s 1).div (r 2) hn⟩

lemma analytic_evolution {D : Law} (h : AnalyticAt ℝ A p) (k : AnalyticAt ℝ W p)
    (hd : Analytic D p) : Analytic (evolution A W D) p := by
  have r := analyticAt_pi_iff.mp h
  have s := analyticAt_pi_iff.mp k
  exact ⟨(r 0).sub ((r 2).mul hd.a),
    ((analyticAt_const (v := (2:ℝ))).mul (r 1)).sub ((r 2).mul hd.b),
    (s 0).sub ((r 2).mul hd.c),(s 1).sub ((r 2).mul hd.d)⟩

lemma last_ne (h : (H p 1)^2 < H p 0 * H p 2) : H p 2 ≠ 0 := by
  intro he
  rw [he,mul_zero] at h
  exact (sq_nonneg _).not_gt h

lemma positive (h : Analytic (normalized H V) p) (he : (H p 1)^2 < H p 0 * H p 2) :
    ((normalized H V).coeff p).elliptic := by
  rw [Coeff.elliptic,Law.coeff,germ_eq h.a,germ_eq h.b]
  change (2*H p 1 / H p 2)^2 < 4*(H p 0 / H p 2)
  have hn := last_ne he
  apply (mul_lt_mul_iff_left₀ (sq_pos_of_ne_zero hn)).mp
  field_simp
  rw [mul_div_cancel_right₀ _ hn]
  nlinarith

end Reduced
end Heat.Flows
