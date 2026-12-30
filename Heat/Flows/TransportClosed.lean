module

public import Heat.Flows.TransportRows
public import Heat.Flows.FrobeniusExistence

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Frobenius
open Metric
open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {J K : Segment} {p q : Labels} {x y : ℝ} {C D : Labels → E →L[ℝ] E}



variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ι : Type*} {R : ι → Labels → E →L[ℝ] F} {S T : ι → ι}


def Satisfies (R : ι → Labels → E →L[ℝ] F) (p : Labels) (z : E) :=
  ∀ i, R i p z = 0

def ClosedRows (R : ι → Labels → E →L[ℝ] F) (S : ι → ι)
    (C : Labels → E →L[ℝ] E) (v p : Labels) :=
  ∀ i z, fderiv ℝ (R i) p v z + R i p (C p z) = R (S i) p z

structure Constrained (R : ι → Labels → E →L[ℝ] F) (S T : ι → ι)
    (C D : Labels → E →L[ℝ] E) (p : Labels) : Prop where
  regular : Regular C D p
  rows : ∀ i, AnalyticAt ℝ (R i) p
  first : ClosedRows R S C e₁ p
  second : ClosedRows R T D e₂ p
  flat : ∀ z, Satisfies R p z →
    left D p z + D p (C p z) = right C p z + C p (D p z)

lemma carry [CompleteSpace E] [CompleteSpace F] {γ : ℝ → Labels} {v : Labels}
    (hγ : AnalyticOnNhd ℝ γ J.inner) (hv : ∀ t ∈ J.inner, HasDerivAt γ v t)
    (hC : ∀ t ∈ J.inner, AnalyticAt ℝ C (γ t))
    (hR : ∀ t ∈ J.inner, ∀ i, AnalyticAt ℝ (R i) (γ t))
    (hd : ∀ t ∈ J.inner, ClosedRows R S C v (γ t)) :
    Carries J (C ∘ γ) (fun t => Satisfies R (γ t)) := by
  intro f hf r hr h
  refine Transport.preserve (C := C ∘ γ) (f := f) (fun i => R i ∘ γ) S
    isOpen_Ioo isPreconnected_Ioo hr (fun _ ht => (hC _ ht).comp (hγ _ ht))
    (fun i _ ht => (hR _ ht i).comp (hγ _ ht)) hf ?_ h
  intro i t ht
  exact (((hR t ht i).differentiableAt.hasFDerivAt.comp_hasDerivAt t
    (hv t ht)).clm_apply (hf _ ht)).congr_deriv (hd t ht i _)

lemma analytic_x (x y : ℝ) : AnalyticAt ℝ (fun t => place t y) x :=
  (coords.symm.toContinuousLinearMap.analyticAt (x,y)).comp (f := fun t => (t,y)) (x := x)
    (analyticAt_id.prod analyticAt_const)

lemma analytic_y (x y : ℝ) : AnalyticAt ℝ (place x) y :=
  (coords.symm.toContinuousLinearMap.analyticAt (x,y)).comp
    (analyticAt_const.prod analyticAt_id)

end Frobenius
end Heat.Flows
