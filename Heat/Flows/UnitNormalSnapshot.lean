module

public import Heat.Flows.UnitNormalIndependence
public import Heat.Flows.HeatSmooth

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Moving
variable {K : Type*} [Field K]
open Speed

open Focal

namespace Spatial
open Heat.Helmholtz
open Heat.Helmholtz.Null (germ germ_eq germ_ne germ_zero germ_add germ_mul Frac)
variable {o : Point} {r s f g q c : Scalar}

variable {B : Set Point} {I : Set ℝ} {u : ℝ → Scalar} {t : ℝ}

lemma to_basic (hd : IsOpen B) (hr : AnalyticOnNhd ℝ r B) (hs : AnalyticOnNhd ℝ s B)
    (hf : AnalyticOnNhd ℝ f B) (ho : o ∈ B) (hb : basicOnArcs r s B f) :
    Fiber.Basic (Heat.Helmholtz.tangent r s) o f := by
  refine ⟨hf _ ho,?_⟩
  filter_upwards [hd.eventually_mem ho] with x hx
  exact Z_of_arc_constant hd hx (hr _ hx) (hs _ hx) (hf _ hx)
    (fun y hy => hb x hx y hy x (mem_arc r s hx))

lemma stable (h : Snapshot.System B I r s u)
    (hr : AnalyticOnNhd ℝ r B) (hs : AnalyticOnNhd ℝ s B) (ho : o ∈ B) (ht : t ∈ I) :
    (space o).Stable (germ (hr _ ho)) (germ (hs _ ho)) (germ (h.analytic _ ht _ ho)) := by
  have hf := h.analytic _ ht
  have hl : AnalyticOnNhd ℝ (laplacian (u t)) B := fun x hx => Fiber.anaLap (hf x hx)
  have hll : AnalyticOnNhd ℝ (laplacian (laplacian (u t))) B :=
    fun x hx => Fiber.anaLap (hl x hx)
  have hlb : basicOnArcs r s B (laplacian (laplacian (u t))) :=
    lap_basic h.time (h.heat.derivative h.dom h.time).heat (fun _ he => h.basic_lap he) ht
  rw [Space.Stable,laplacian_germ,laplacian_germ]
  exact ⟨horizontal (hr _ ho) (hs _ ho) (to_basic h.dom hr hs hf ho (h.basic _ ht)),
    horizontal (hr _ ho) (hs _ ho) (to_basic h.dom hr hs hl ho (h.basic_lap ht)),
    horizontal (hr _ ho) (hs _ ho) (to_basic h.dom hr hs hll ho hlb)⟩

end Spatial

end Moving
end Heat.Flows
