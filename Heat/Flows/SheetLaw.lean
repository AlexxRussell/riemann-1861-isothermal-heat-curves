module

public import Heat.Flows.SheetMetric

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace TwoSheet
open Heat.Helmholtz.Fiber.Order Heat.Flows.Bivariate

variable {p : Labels} {f g : germs p}

open FiniteHeat Thermal Heat.Helmholtz Heat.Helmholtz.Fiber
variable {B : Set Point} {a b : Scalar} {E : Point → Point → Prop} {x y : Point} {ho : IsOpen B}

namespace Branch

variable {D : Frame B E a b} (L : Branch D p)

lemma same (M : Branch D p) (v : core ho E) : L.expr v = M.expr v := by
  apply (Bivariate.eq_iff (L.analytic v) (M.analytic v)).mpr
  filter_upwards [L.near,M.near,L.sec,M.sec] with q hl hm hs ht
  exact (core_stable v).spatial.2 _ (D.sub hl) _ (D.sub hm)
    (D.common _ hl _ hm (hs.trans ht.symm))

theorem law (v : core ho E) : L.row.law (L.expr v) (L.expr (generator ho E v)) := by
  apply Subtype.ext
  apply Germ.coe_eq.mpr
  have h := L.factor v L.mem L.sec.self_of_nhds
  have hg := L.ana.continuousAt.eventually (eventually_eventually_nhds.mpr h)
  have hn := (L.gramAnalytic 2).continuousAt.eventually_ne (positive L.reg).ne'
  filter_upwards [L.near,L.sec,(L.analytic v).eventually_analyticAt,hg,hn] with q hq he hf hs h₂
  let z := L.lift q
  let F := L.along v
  let G := gram a b z
  let k := (G 2)⁻¹
  change G 0*k*step e₁ (step e₁ F) q + 2*(G 1*k)*step e₁ (step e₂ F) q +
      step e₂ (step e₂ F) q + laplacian a z*k*step e₁ F q + laplacian b z*k*step e₂ F q =
        k * extend B (generator ho E v).val z
  have ha : AnalyticAt ℝ F (pair a b z) := by rw [show pair a b z = q from he]; exact hf
  have hh := (lap_congr hs).trans
    (lap_chain (D.left _ hq).contDiffAt (D.right _ hq).contDiffAt ha.contDiffAt)
  rw [extend_mem _ (D.sub hq),generator_apply,hh,he,normal_steps hf]
  simp only [dot₃,Matrix.cons_val,drift,pair,linear_eval]
  have hk : G 2 * k = 1 := mul_inv_cancel₀ h₂
  change G 0*k*step e₁ (step e₁ F) q + 2*(G 1*k)*step e₁ (step e₂ F) q +
      step e₂ (step e₂ F) q + laplacian a z*k*step e₁ F q + laplacian b z*k*step e₂ F q =
    k * (step e₁ (step e₁ F) q * G 0 + 2 * step e₁ (step e₂ F) q * G 1 +
       step e₂ (step e₂ F) q * G 2 + (laplacian a z * step e₁ F q + laplacian b z * step e₂ F q))
  linear_combination -step e₂ (step e₂ F) q * hk

theorem detect (ho : IsOpen B) (hc : IsPreconnected B) (M : Branch D p)
    (h : ¬ ∃ r : ℝ, gram a b (L.lift p) = r • gram a b (M.lift p)) :
    Nonempty (Fields.Observation (generator ho E) 4) := by
  refine Row.finite_type (L.model ho hc) L.elliptic (L.different M h) L.law ?_
  intro y
  change M.row.law (L.expr y) (L.expr (generator ho E y))
  rw [L.same M,L.same M]
  exact M.law y

end Branch
end TwoSheet
end Heat.Flows
