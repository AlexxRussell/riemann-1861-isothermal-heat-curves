module

public import Heat.Flows.TranslationPlaneHypotheses

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace TranslationODE
open Speed

variable {K : Type*} [Field K]
variable {r a b f g : K}

namespace Spatial
open Heat.Helmholtz FiniteHeat
open Heat.Helmholtz.Null (Frac germ germ_zero germ_eq)
open Moving.Spatial (space)
variable {B U : Set Point} {r s f g : Scalar} {o x : Point} {I : Set ℝ} {u : ℝ → Scalar}

lemma extend (hc : IsPreconnected B) (hx : o ∈ B) (ha : AnalyticOnNhd ℝ f B)
    (hb : AnalyticOnNhd ℝ g B) (he : germ (ha _ hx) = germ (hb _ hx)) :
    ∀ y ∈ B, f y = g y :=
  fun _ hy => ha.eqOn_of_preconnected_of_eventuallyEq hb hc hx ((germ_eq _ _).mp he) hy

lemma lap_zero (hc : IsPreconnected B) (hx : o ∈ B) (ha : AnalyticOnNhd ℝ f B)
    (he : Null.lap (germ (ha _ hx)) = 0) :
    ∀ y ∈ B, laplacian f y = 0 := by
  rw [lap_germ] at he
  exact extend (g := 0) hc hx (fun _ hy => Fiber.anaLap (ha _ hy))
    (fun _ _ => analyticAt_const) (he.trans ((germ_zero _).mpr (Eventually.of_forall fun _ => rfl)).symm)

lemma lap_scaled (hc : IsPreconnected B) (hx : o ∈ B) (ha : AnalyticOnNhd ℝ f B)
    (hs : AnalyticOnNhd ℝ s B) (c : ℝ)
    (he : Null.lap (germ (ha _ hx)) = Null.C o c * (germ (hs _ hx).rexp)^2) :
    ∀ y ∈ B, laplacian f y = c*exp (s y)^2 := by
  rw [lap_germ,pow_two,Null.germ_mul,Null.germ_scale] at he
  simp only [pow_two]
  exact extend (g := (fun _ => c) * ((exp ∘ s)*(exp ∘ s))) hc hx
    (fun _ hy => Fiber.anaLap (ha _ hy))
    (fun _ hy => analyticAt_const.mul ((hs _ hy).rexp.mul (hs _ hy).rexp)) he

lemma C_germ (o : Point) (c : ℝ) :
    Null.C o c = germ (show AnalyticAt ℝ (fun _ : Point => c) o from analyticAt_const) :=
  ((Null.germ_const _ _).mpr EventuallyEq.rfl).symm

lemma mix_eq (hc : IsPreconnected B) (hx : o ∈ B) (ha : AnalyticOnNhd ℝ r B)
    (hs : AnalyticOnNhd ℝ s B) (c d : ℝ)
    (he : Null.G (germ (ha _ hx)) (germ (hs _ hx)) =
      (germ (hs _ hx).rexp)^2*(Null.C o c*germ (hs _ hx)+Null.C o d)) :
    ∀ y ∈ B, gradient r y ⬝ᵥ gradient s y = exp (s y)^2 * (c*s y+d) := by
  rw [Null.dot_germ,pow_two,Null.germ_mul,Null.germ_scale,C_germ,Null.germ_add,Null.germ_mul] at he
  simp only [pow_two]
  exact extend (f := fun y => gradient r y ⬝ᵥ gradient s y)
    (g := ((exp ∘ s)*(exp ∘ s))*((fun _ => c)*s+(fun _ => d))) hc hx
    (fun _ hy => anaDot (anaGrad (ha _ hy)) (anaGrad (hs _ hy)))
    (fun _ hy => ((hs _ hy).rexp.mul (hs _ hy).rexp).mul
      ((analyticAt_const.mul (hs _ hy)).add analyticAt_const)) he

end Spatial

end TranslationODE
end Heat.Flows
