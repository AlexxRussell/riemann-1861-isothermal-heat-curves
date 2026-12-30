module

public import Heat.Flows.FieldDirection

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


lemma Presented.next (h : Presented p F G) (v : Labels) : Presented p (dir v F) (D v G) := by
  induction h with
  | @lift f h =>
    rw [D_C,value]
    apply (Presented.lift (step_analytic h v)).congr
    filter_upwards [h.eventually_analyticAt] with q hq
    rw [← (Presented.lift hq).mark_dir,D_C,value]
    simp [atMark]
  | var =>
    rw [D_X]
    have hc := Presented.lift (p := p)
      (show AnalyticAt ℝ (fun _ : Labels => (0:ℝ)) p from analyticAt_const)
    rw [show Bivariate.atPoint (show AnalyticAt ℝ (fun _ : Labels => (0:ℝ)) p
      from analyticAt_const) = 0 from rfl,map_zero,map_zero] at hc
    apply hc.congr
    filter_upwards with q
    rw [← (Presented.var (p := q)).mark_dir,D_X,map_zero]
  | add hf hh ih ik =>
    rw [map_add]
    apply (ih.add ik).congr
    filter_upwards [hf.nearby,hh.nearby] with q ⟨G,hg⟩ ⟨J,hj⟩
    rw [Pi.add_apply,← (hg.add hj).mark_dir,← hg.mark_dir,← hj.mark_dir,map_add,map_add]
  | mul hf hh ih ik =>
    rw [D_mul]
    apply ((ih.mul hh).add (hf.mul ik)).congr
    filter_upwards [hf.nearby,hh.nearby] with q ⟨G,hg⟩ ⟨J,hj⟩
    rw [Pi.add_apply,Pi.mul_apply,Pi.mul_apply,← (hg.mul hj).mark_dir,
      D_mul,map_add,map_mul,map_mul,hg.mark_dir,hj.mark_dir,hg.mark,hj.mark]
  | congr hf he ih =>
    apply ih.congr
    filter_upwards [hf.nearby,eventually_eventually_nhds.mpr he] with q ⟨G,hg⟩ hq
    rw [← hg.mark_dir,← (hg.congr hq).mark_dir]

end Field
end Spectral
end Heat.Flows
