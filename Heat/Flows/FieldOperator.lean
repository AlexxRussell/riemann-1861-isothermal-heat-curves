module

public import Heat.Flows.FieldLeading
public import Heat.Flows.TransportTransfer

@[expose] public section

noncomputable section
namespace Heat.Flows
open Filter Set


namespace Spectral
open Polynomial Module


namespace Field
open Bivariate Heat.Helmholtz.Fiber.Order
open scoped Topology
variable {p q v : Labels}

variable {F H : Family} {G J : Poly p} {t : ℝ}

open scoped ContDiff
open ContinuousLinearMap
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Z : E →L[ℝ] E}


def applyAt (Z : E →L[ℝ] E) (F : Family) : Labels → E →L[ℝ] E :=
  fun q => aeval Z (F q)

lemma apply_C (Z : E →L[ℝ] E) (a : ℝ) :
    aeval Z (Polynomial.C a) = a • (1 : E →L[ℝ] E) := by
  rw [aeval_C,Algebra.algebraMap_eq_smul_one]

lemma Presented.operator (h : Presented p F G) (Z : E →L[ℝ] E) :
    AnalyticAt ℝ (applyAt Z F) p ∧
      ∀ v, fderiv ℝ (applyAt Z F) p v = aeval Z (atMark p (D v G)) := by
  induction h with
  | @lift f hf =>
    have he : applyAt Z (fun q => C (f q)) = fun q => f q • (1 : E →L[ℝ] E) :=
      funext fun q => apply_C _ _
    rw [he]
    refine ⟨((hf.contDiffAt (n := ω)).smul contDiffAt_const).analyticAt,fun v => ?_⟩
    erw [fderiv_smul_const hf.differentiableAt (1 : E →L[ℝ] E),D_C,Bivariate.value]
    change _ = aeval Z (Polynomial.map (evaluate p) (Polynomial.C (Bivariate.atPoint (step_analytic hf v))))
    rw [Polynomial.map_C,evaluate_at,apply_C]
    rfl
  | var =>
    have he : applyAt Z (fun _ => Polynomial.X) = fun _ => Z := funext fun _ => aeval_X _
    rw [he]
    exact ⟨analyticAt_const,fun _ => by simp⟩
  | @add F H G J hf hh ih ik =>
    have he : applyAt Z (F + H) = applyAt Z F + applyAt Z H := funext fun q => map_add (aeval Z) (F q) (H q)
    rw [he]
    refine ⟨ih.1.add ik.1,fun v => ?_⟩
    rw [fderiv_add ih.1.differentiableAt ik.1.differentiableAt]
    change fderiv ℝ (applyAt Z F) p v + fderiv ℝ (applyAt Z H) p v = _
    rw [ih.2,ik.2,map_add,map_add,map_add]
  | @mul F H G J hf hh ih ik =>
    have he : applyAt Z (F * H) = applyAt Z F * applyAt Z H := funext fun q => map_mul (aeval Z) (F q) (H q)
    rw [he]
    refine ⟨ih.1.mul ik.1,fun v => ?_⟩
    rw [fderiv_mul' ih.1.differentiableAt ik.1.differentiableAt]
    change applyAt Z _ p * fderiv ℝ _ p v + fderiv ℝ _ p v * applyAt Z _ p = _
    rw [ih.2,ik.2,D_mul,map_add,map_mul,map_mul,hf.mark,hh.mark,map_add,map_mul,map_mul,add_comm]
    rfl
  | @congr F H G hf he ih =>
    have eq : applyAt Z F =ᶠ[𝓝 p] applyAt Z H := he.mono fun _ eq => congrArg (aeval Z) eq
    exact ⟨ih.1.congr eq,fun d => by rw [← Filter.EventuallyEq.fderiv_eq eq,ih.2]⟩

end Field
end Spectral
end Heat.Flows
