module

public import Heat.Flows.MovingVariation

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Moving
variable {K : Type*} [Field K]
open Speed

namespace Spatial
open Heat.Helmholtz Transnormal
open scoped ContDiff

variable {B U : Set Point} {r s f : Scalar} {x y : Point}
    {A : Labels → Point} {W V : Labels → Labels}

namespace Vertical
variable (h : LineChart B r s A vertical W V)
include h

def slope (r s : Scalar) (V : Labels → Labels) (i : Fin 2) (x : Point) :=
  V (pair r s x) i

lemma slope_eq (hx : x ∈ B) (hy : y ∈ B) (he : pair r s y = pair r s x)
    (hn : speed s y ≠ speed s x) (i : Fin 2) :
    slope r s V i x = (drift r s y i - drift r s x i)/(speed s y - speed s x) := by
  rw [eq_div_iff (sub_ne_zero.mpr hn),(line h hy).2,(line h hx).2,he]
  simp only [slope,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

lemma slope_analytic (hx : x ∈ B) (i : Fin 2) : AnalyticAt ℝ (slope r s V i) x := by
  obtain ⟨y,hy,hne⟩ := different h Subset.rfl h.dom hx
  have hy' := (on_arc hy).1
  obtain ⟨σ,hσ,hc,hw⟩ := (chart h).slice h.first h.second hx hy
  let g := σ ∘ pair r s
  have hg : AnalyticAt ℝ g x := hc.comp (labels h hx)
  have gy : g x = y := hσ
  have hgy : g x ∈ B := gy.symm ▸ hy'
  have H (z) (hz : z ∈ B) : AnalyticAt ℝ (fun v => drift r s v i) z :=
    analyticAt_pi_iff.mp (Snapshot.drift_analytic (h.first _ hz) (h.second _ hz)) i
  have L (z) (hz : z ∈ B) := speed_analytic (h.second z hz)
  have hu := ((H _ hgy).comp hg).sub (H _ hx)
  have hv := ((L _ hgy).comp hg).sub (L _ hx)
  have hn : (speed s ∘ g - speed s) x ≠ 0 := sub_ne_zero.mpr (by
    change speed s (g x) ≠ speed s x
    rwa [gy])
  apply (hu.div hv hn).congr
  filter_upwards [hw,h.dom.mem_nhds hx,hv.continuousAt.eventually_ne hn] with z hz hz' hn'
  exact (slope_eq h hz' (on_arc hz).1 (pair_eq_iff.mpr (on_arc hz).2)
    (sub_ne_zero.mp hn') i).symm

end Vertical
end Spatial

end Moving
end Heat.Flows
