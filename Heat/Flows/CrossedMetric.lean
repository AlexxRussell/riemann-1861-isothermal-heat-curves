module

public import Heat.Flows.CrossedReflect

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


/-- Use the cylindrical radius in the first two coordinates and a branch
of the angle in the plane of the last two coordinates. -/
structure Frame (B D : Set Point) (θ : Scalar) : Prop where
  dom : IsOpen B
  away : ∀ x ∈ B, 0 < r x
  maps : MapsTo reflect B D
  angle : Polar.Branch D θ

theorem frame (hr : 0 < ρ) (hx : ρ ≤ r c) (hz : ρ ≤ r (reflect c)) :
    Frame (ball c ρ) (ball (reflect c) ρ) (Polar.angle (reflect c)) :=
  ⟨open_ball _ _,(Polar.branch hr hx).away,fun _ hy => reflect_mem hy,Polar.branch hr hz⟩

namespace Frame
variable (h : Frame B D θ) (hx : x ∈ B)

include h hx

lemma smooth : AnalyticAt ℝ (θ ∘ reflect) x :=
  (h.angle.ana _ (h.maps hx)).comp (reflect_analytic x)

lemma derivative : gradient (θ ∘ reflect) x =
    ![0,cos (θ (reflect x)) / r (reflect x), -sin (θ (reflect x)) / r (reflect x)] := by
  rw [reflect_grad,h.angle.grad (h.maps hx),reflect_apply]
  rfl

lemma norm : gradient (θ ∘ reflect) x ⬝ᵥ gradient (θ ∘ reflect) x = 1/(r (reflect x))^2 := by
  rw [reflect_grad,reflect_dot,h.angle.norm (h.maps hx)]

lemma product : gradient r x ⬝ᵥ gradient (θ ∘ reflect) x =
    sin (θ (reflect x))*cos (θ (reflect x))/r x := by
  rw [Polar.grad_radius (h.away _ hx),h.derivative hx,dot₃]
  have hy : r (reflect x) * sin (θ (reflect x)) = x 1 := h.angle.y _ (h.maps hx)
  simp only [cons_val,zero_mul,mul_zero,add_zero,zero_add]
  rw [← hy]
  have ha := h.angle.away _ (h.maps hx)
  have hb := h.away _ hx
  field_simp

lemma independent : regular r (θ ∘ reflect) x := by
  have hr := h.away _ hx
  have hr' := h.angle.away _ (h.maps hx)
  have hn : gradient r x ≠ 0 := by
    intro e
    have hh := Polar.radius_unit hr
    rw [e,zero_dotProduct] at hh
    exact zero_ne_one hh
  intro he
  obtain ⟨v,hv⟩ := Heat.Helmholtz.parallel he hn
  have hz := congrFun hv 2
  rw [h.derivative hx,Polar.grad_radius hr] at hz
  simp [hr'.ne'] at hz
  have hm := h.product hx
  rw [hz,zero_mul,zero_div,hv,dotProduct_smul,Polar.radius_unit hr,smul_eq_mul,mul_one] at hm
  have hh := h.norm hx
  rw [hv,hm,zero_smul,zero_dotProduct] at hh
  exact (by positivity : 0 < 1/(r (reflect x))^2).ne hh

lemma gram_eq : gram r (θ ∘ reflect) x = metric (pair r (θ ∘ reflect) x) +
    (1/(r (reflect x))^2) • vertical (pair r (θ ∘ reflect) x) := by
  rw [gram,Polar.radius_unit (h.away _ hx),h.product hx,h.norm hx]
  funext i
  fin_cases i <;> simp [metric,vertical,Split.last,pair]

lemma drift_eq : drift r (θ ∘ reflect) x = driftField (pair r (θ ∘ reflect) x) := by
  rw [drift,pair,Polar.lap_radius (h.away _ hx),reflect_lap,h.angle.harmonic (h.maps hx)]
  rfl

end Frame

end Crossed
end Transnormal
end Heat.Flows
