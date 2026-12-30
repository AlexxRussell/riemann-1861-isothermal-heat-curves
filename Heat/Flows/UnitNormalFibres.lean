module

public import Heat.Flows.UnitNormalForm
public import Heat.Flows.SurfaceFrame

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
open Heat.Helmholtz Transnormal
open scoped ContDiff

variable {B U : Set Point} {r s f : Scalar} {x y : Point}
    {A : Labels → Point} {W V : Labels → Labels}

variable {I : Set ℝ} {u : ℝ → Scalar}

variable {a : Support} {F : ℝ → ℝ}

namespace Form
variable (f₀ : Form B r a F)
include f₀

lemma level (hy : y ∈ B) (hx : x ∈ B) :
    r y = r x ↔ a.dist 0 y = a.dist 0 x := by
  rw [f₀.represents hy,f₀.represents hx]
  exact ⟨f₀.injective (mem_image_of_mem _ hy) (mem_image_of_mem _ hx),congrArg F⟩

theorem fibres (s : Scalar) (hU : U ⊆ B) (hx : x ∈ U) :
    Heat.Flows.fibre r s U x = Heat.Flows.fibre (a.dist 0) s U x := by
  ext y
  exact ⟨fun ⟨hy,hr,hs⟩ => ⟨hy,(f₀.level (hU hy) (hU hx)).mp hr,hs⟩,
    fun ⟨hy,hr,hs⟩ => ⟨hy,(f₀.level (hU hy) (hU hx)).mpr hr,hs⟩⟩

theorem arcs (s : Scalar) (hU : U ⊆ B) (hx : x ∈ U) :
    arc r s U x = arc (a.dist 0) s U x :=
  congrArg (fun S => connectedComponentIn S x) (f₀.fibres s hU hx)

lemma grad (hB : IsOpen B) (hx : x ∈ B) :
    gradient r x = deriv F (a.dist 0 x) • gradient (a.dist 0) x := by
  rw [grad_congr (f₀.represents.eventuallyEq_of_mem (hB.mem_nhds hx)),
    Weighted.grad_scalar (f₀.ana hx).differentiableAt
      (f₀.analytic _ (mem_image_of_mem _ hx)).differentiableAt]

lemma perp (hB : IsOpen B) (hx : x ∈ B) (ho : gradient r x ⬝ᵥ gradient s x = 0) :
    gradient (a.dist 0) x ⬝ᵥ gradient s x = 0 := by
  rw [f₀.grad hB hx,smul_dotProduct,smul_eq_mul] at ho
  exact (mul_eq_zero.mp ho).resolve_left (f₀.derivative _ (mem_image_of_mem _ hx))

lemma chart (H : Snapshot.Chart B r s) : Snapshot.Chart B (a.dist 0) s := by
  refine ⟨H.dom,fun _ hx => (f₀.ana hx).contDiffAt,H.right,?_⟩
  intro x hx he
  apply H.reg x hx
  rw [f₀.grad H.dom hx,map_smul,LinearMap.smul_apply,he,smul_zero]

theorem system (H : Snapshot.System B I r s u) : Snapshot.System B I (a.dist 0) s u := by
  refine ⟨f₀.chart H.toChart,H.conn,H.time,H.heat,?_,H.spans⟩
  intro t ht x hx
  change basicOn (arc (a.dist 0) s B x) (u t)
  rw [← f₀.arcs s Subset.rfl hx]
  exact H.basic t ht x hx

end Form
end Spatial

end Moving
end Heat.Flows
