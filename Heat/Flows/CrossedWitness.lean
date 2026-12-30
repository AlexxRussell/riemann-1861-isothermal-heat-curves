module

public import Heat.Flows.CrossedChart
public import Heat.Flows.TransWave

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Transnormal
open Quadratic Thermal Bivariate Split FiniteHeat Heat.Helmholtz
open scoped ContDiff

variable {B U : Set Point} {a b f : Scalar} {x : Point} {I J : Set ℝ} {u : ℝ → Scalar}
    {E : Point → Point → Prop} {A : Labels → Point} {W : Labels → Labels}
    {p : Labels} {F : Labels → ℝ} {t s : ℝ} {L M : ℝ → ℝ → ℝ}


namespace Crossed
open Heat.Weighted
variable {c : Point} {ρ : ℝ} {θ : Scalar}

variable {D : Set Point}


def witness (θ : Scalar) := lifted r (θ ∘ reflect) (wave 1) 1

namespace Frame
variable (h : Frame B D θ)

include h

theorem solve_wave (hi : IsOpen I) :
    solves B (fibres r (θ ∘ reflect)) I (witness θ) := by
  have hg : Good (r '' B) I (wave 1) := wave_good 1
  have hh : radialHeat (r '' B) I (wave 1) := by
    rintro t ht _ ⟨y,hy,rfl⟩
    apply wave_equation
    exact mul_one_div_cancel (h.away _ hy).ne'
  have he : LawOn (pair r (θ ∘ reflect) '' B) I metric driftField (wave 1)
      (fun _ _ => 1) := by
    rw [← fst_image r (θ ∘ reflect)] at hg hh
    exact law_const hg hh 1
  refine ⟨Transnormal.solve h.chart hi hg (Good.static (fun _ _ => analyticAt_const)) he,?_⟩
  intro t _ _ _ _ _ hy
  exact congrArg (affine (wave 1) (fun _ _ => 1) t) hy

theorem spanning_system (hc : IsPreconnected B) (hi : IsOpen I) (ht : I.Nonempty) :
    Snapshot.System B I r (θ ∘ reflect) (witness θ) ∧
    ∀ t ∈ I, basicOnFibres r (θ ∘ reflect) B (witness θ t) := by
  have H := h.chart
  have hw := h.solve_wave hi
  refine ⟨⟨⟨H.dom,fun _ hy => (H.first _ hy).contDiffAt,fun _ hy => (H.second _ hy).contDiffAt,
    H.reg⟩, hc, hi, hw.1, fun t hu => arcs_iff.mp
      (fun y hy z hz e => hw.2 t hu y hy z hz (fibre_includes y hy z hz e)),?_⟩,hw.2⟩
  intro x hx
  obtain ⟨t,hu,v,hv,hn⟩ := two_times hi ht
  exact (spans H hx (wave_good 1) 1).mpr
    ⟨one_ne_zero,t,hu,v,hv,wave_separates zero_le_one (h.away _ hx).ne' hn⟩

theorem infinite (hb : B.Nonempty) (hi : IsOpen I) (ht : I.Nonempty)
    (he : Six.Pencil.Fits B r (θ ∘ reflect) E) :
    ¬ FiniteDimensional ℝ (Fields.space h.dom hi E) := by
  apply Transnormal.infinite (κ := 1) h.chart
    (fun _ hy => Polar.radius_unit (h.away _ hy)) _ zero_le_one hb hi ht he
  intro y hy
  rw [Polar.lap_radius (h.away _ hy),mul_one_div_cancel (h.away _ hy).ne']

end Frame

end Crossed
end Transnormal
end Heat.Flows
