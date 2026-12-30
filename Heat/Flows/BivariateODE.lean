module

public import Heat.Flows.Bivariate
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Bivariate
open scoped ContDiff


variable {p : Labels} {F : Labels → ℝ}

lemma constant (f : germs p) (hx : X f = 0) (hy : Y f = 0) :
    ∃ c : ℝ, f = scalar p c := by
  obtain ⟨F,hF,rfl⟩ := rep f
  have h₁ := (zero_iff (step_analytic hF e₁)).mp hx
  have h₂ := (zero_iff (step_analytic hF e₂)).mp hy
  have hh : ∀ᶠ z in 𝓝 p, DifferentiableAt ℝ F z ∧ fderiv ℝ F z = 0 := by
    filter_upwards [hF.eventually_analyticAt,h₁,h₂] with z hz he hf
    refine ⟨hz.differentiableAt,?_⟩
    ext v
    change fderiv ℝ F z e₁ = 0 at he
    change fderiv ℝ F z e₂ = 0 at hf
    rw [labels_decomp v,map_add,map_smul,map_smul,he,hf]
    simp
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp hh
  obtain ⟨c,hc⟩ := Metric.isOpen_ball.exists_is_const_of_fderiv_eq_zero
    (convex_ball p r).isPreconnected
    (f := F) (fun _ hx => (hs hx).1.differentiableWithinAt) (fun _ hx => (hs hx).2)
  refine ⟨c,(eq_iff _ _).mpr ?_⟩
  filter_upwards [Metric.ball_mem_nhds p hr] with z hz
  exact hc z hz

theorem straight (f : germs p) (hx : X (X f) = 0) (hy : Y f = 0) :
    ∃ c d : ℝ, f = scalar p c + scalar p d * label p 0 := by
  obtain ⟨d,hd⟩ := constant (X f) hx (by rw [yx,hy]; simp)
  obtain ⟨c,hc⟩ := constant (f - scalar p d * label p 0)
    (by simp [show diff e₁ f = _ from hd]) (by simp [show diff e₂ f = 0 from hy])
  exact ⟨c,d,sub_eq_iff_eq_add.mp hc⟩

def C (p : Labels) : germs p := atPoint
  (show AnalyticAt ℝ (fun z : Labels => cos (z 0)) p from ContDiffAt.analyticAt (by fun_prop))
def S (p : Labels) : germs p := atPoint
  (show AnalyticAt ℝ (fun z : Labels => sin (z 0)) p from ContDiffAt.analyticAt (by fun_prop))

lemma step_cos (v q : Labels) :
    step v (fun z => cos (z 0)) q = -sin (q 0) * v 0 := by
  have h := ((hasFDerivAt_apply (𝕜 := ℝ) 0 q).cos).fderiv
  rw [step,h]
  rfl

lemma step_sin (v q : Labels) :
    step v (fun z => sin (z 0)) q = cos (q 0) * v 0 := by
  have h := ((hasFDerivAt_apply (𝕜 := ℝ) 0 q).sin).fderiv
  rw [step,h]
  rfl

@[simp] lemma xC : X (C p) = -S p := by
  apply Subtype.ext
  exact (show (step e₁ (fun z => cos (z 0))) =ᶠ[𝓝 p] fun z => -sin (z 0) from
    Eventually.of_forall fun z => by rw [step_cos]; simp [e₁]).germ_eq

@[simp] lemma xS : X (S p) = C p := by
  apply Subtype.ext
  exact (show (step e₁ (fun z => sin (z 0))) =ᶠ[𝓝 p] fun z => cos (z 0) from
    Eventually.of_forall fun z => by rw [step_sin]; simp [e₁]).germ_eq

@[simp] lemma yC : Y (C p) = 0 := by
  apply Subtype.ext
  exact (show (step e₂ (fun z => cos (z 0))) =ᶠ[𝓝 p] fun _ => 0 from
    Eventually.of_forall fun z => by rw [step_cos]; simp [e₂]).germ_eq

@[simp] lemma yS : Y (S p) = 0 := by
  apply Subtype.ext
  exact (show (step e₂ (fun z => sin (z 0))) =ᶠ[𝓝 p] fun _ => 0 from
    Eventually.of_forall fun z => by rw [step_sin]; simp [e₂]).germ_eq

lemma circle (p : Labels) : C p * C p + S p * S p = 1 := by
  apply Subtype.ext
  exact (show (fun z => cos (z 0) * cos (z 0) + sin (z 0) * sin (z 0)) =ᶠ[𝓝 p]
    fun _ => 1 from Eventually.of_forall fun z => by simpa [sq] using cos_sq_add_sin_sq (z 0)).germ_eq


theorem sinusoidal (f : germs p) (hx : X (X f) + f = 0) (hy : Y f = 0) :
    ∃ a b : ℝ, f = scalar p a * C p + scalar p b * S p := by
  have hx' : diff e₁ (diff e₁ f) = -f := eq_neg_of_add_eq_zero_left hx
  have hy' : diff e₂ (diff e₁ f) = 0 := by change Y (X f) = 0; rw [yx,hy];simp
  have hz : diff e₂ f = 0 := hy
  obtain ⟨a,ha⟩ := constant (f*C p-X f*S p)
    (by simp [hx'];ring) (by simp [hy',hz])
  obtain ⟨b,hb⟩ := constant (f*S p+X f*C p)
    (by simp [hx']) (by simp [hy',hz])
  refine ⟨a,b,?_⟩
  rw [← ha,← hb]
  linear_combination -f * circle p

end Bivariate
end Heat.Flows
