module

public import Heat.Flows.SixUnique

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


/-- Coefficients in order x, y, 1, the two independent quadratics,
and the one cubic. The label origin need not be in the image. -/
def poly (v : Coeff 6) (z : Labels) : ℝ :=
  v 0*z 0+v 1*z 1+v 2 +
    quadratic (v 3) (v 4) (m.last (v 3) (v 4)) (z 0) (z 1) +
    cubic (v 5*m.R) (v 5*m.S) (v 5*m.T) (v 5*m.U) (z 0) (z 1)

lemma analytic (v : Coeff 6) (p : Labels) : AnalyticAt ℝ (m.poly v) p := by
  apply ContDiffAt.analyticAt
  unfold poly quadratic cubic
  fun_prop

lemma germ (v : Coeff 6) : Bivariate.atPoint (m.analytic v p) = m.expansion p v := by
  rfl

def family (B : Set Point) (a b : Scalar) : Coeff 6 →ₗ[ℝ] (B → ℝ) where
  toFun v x := m.poly v (pair a b x)
  map_add' := by
    intro v w
    funext x
    simp only [poly,quadratic,cubic,last,Pi.add_apply]
    ring
  map_smul' := by
    intro r v
    funext x
    simp only [poly,quadratic,cubic,last,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    ring

lemma injective {B : Set Point} {a b : Scalar} {x : Point} (hr : m.regular)
    (ho : IsOpen B) (hx : x ∈ B) (ha : AnalyticAt ℝ a x) (hb : AnalyticAt ℝ b x)
    (hg : Heat.Flows.regular a b x) :
    Function.Injective (m.family B a b) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  apply m.unique (p := pair a b x) hr
  rw [←m.germ,zero_iff]
  exact recover_identity ha hb hg ((ho.eventually_mem hx).mono fun y hy => congrFun hv ⟨y,hy⟩)

end Pencil
end Six
end Heat.Flows
