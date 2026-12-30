module

public import Heat.Flows.SixPolynomial

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Six
open Bivariate Thermal FiniteHeat
open scoped ContDiff

variable {p : Labels} {F : Labels → ℝ}

namespace Pencil
variable (m : Pencil) {f : germs p}


def metric (p : Labels) : Point := ![4*p 0+m.r,m.s,4*p 1+m.t]
def axis (_ : Labels) : Point := ![m.A,m.B,m.C]
def drift (_ : Labels) : Labels := ![m.u,m.v]
def reduce := LineChart.reduce m.metric m.drift
def constraint := LineChart.transverse m.axis 0

abbrev Chart (B : Set Point) (a b : Scalar) := LineChart B a b m.metric m.axis m.drift 0

lemma constraint_eq (h : AnalyticAt ℝ F p) :
    m.transverse (Bivariate.atPoint h) = 0 ↔ m.constraint F =ᶠ[𝓝 p] 0 := by
  have he : (fun z => m.A*step e₁ (step e₁ F) z+2*m.B*step e₁ (step e₂ F) z+
      m.C*step e₂ (step e₂ F) z) =ᶠ[𝓝 p] m.constraint F := by
    filter_upwards [h.eventually_analyticAt] with q hq
    rw [constraint,LineChart.transverse,normal_steps hq]
    simp only [axis,dot₃,Matrix.cons_val,Pi.zero_apply,map_zero,add_zero]
    ring
  rw [Subtype.ext_iff]
  change ((fun z => m.A*step e₁ (step e₁ F) z+2*m.B*step e₁ (step e₂ F) z+
    m.C*step e₂ (step e₂ F) z) : Germ (𝓝 p) ℝ) = ((0 : Labels → ℝ) : Germ (𝓝 p) ℝ) ↔ _
  rw [Germ.coe_eq]
  exact ⟨fun ht => he.symm.trans ht,he.trans⟩

lemma reduce_analytic (h : AnalyticAt ℝ F p) : AnalyticAt ℝ (m.reduce F) p := by
  have hx : AnalyticAt ℝ (fun z : Labels => 4*z 0+m.r) p := by
    apply ContDiffAt.analyticAt
    fun_prop
  have hy : AnalyticAt ℝ (fun z : Labels => 4*z 1+m.t) p := by
    apply ContDiffAt.analyticAt
    fun_prop
  have hd : AnalyticAt ℝ (fun z => fderiv ℝ F z (![m.u,m.v] : Labels)) p :=
    (h.fderiv.contDiffAt.clm_apply contDiffAt_const).analyticAt
  have hj := ((((normal_coord h 0).mul hx).add
    ((normal_coord h 1).mul (analyticAt_const (v := m.s)))).add
      ((normal_coord h 2).mul hy)).add hd
  apply hj.congr
  filter_upwards with z
  simp only [reduce,LineChart.reduce,metric,drift,dot₃,Matrix.cons_val,Pi.add_apply,Pi.mul_apply]

lemma reduce_eq (h : AnalyticAt ℝ F p) :
    Bivariate.atPoint (m.reduce_analytic h) = m.evolution (Bivariate.atPoint h) := by
  apply Subtype.ext
  apply Germ.coe_eq.mpr
  filter_upwards [h.eventually_analyticAt] with q hq
  change m.reduce F q = (4*q 0+m.r)*step e₁ (step e₁ F) q+
    2*m.s*step e₁ (step e₂ F) q+(4*q 1+m.t)*step e₂ (step e₂ F) q+
    m.u*step e₁ F q+m.v*step e₂ F q
  rw [reduce,LineChart.reduce,normal_steps hq]
  simp only [metric,drift,dot₃,Matrix.cons_val,linear_eval,step]
  ring

end Pencil
end Six
end Heat.Flows
