module

public import Heat.Flows.EqualAxis
public import Heat.Flows.EqualHessian

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace EqualMetric
open Snapshot Heat.Helmholtz Heat.Helmholtz.Fiber Quadratic Thermal FiniteHeat

variable {B : Set Point} {I : Set ℝ} {a b f g F G : Scalar} {x y d w : Point}


def speed (d w : Point) : Scalar := fun x => motion d w x ⬝ᵥ motion d w x
def radius (d w : Point) : Point → Point := fun x => motion d w x ⨯₃ w
def radial (d w : Point) (f : Scalar) : Scalar :=
  fun x => (radius d w x ⬝ᵥ gradient f x) / speed d w x

variable (h : Data B a b) (k : Axis B a b d w)

lemma speed_positive (k : Axis B a b d w) (hx : x ∈ B) : 0 < speed d w x :=
  dot_pos (k.nonzero x hx)

lemma vertical_axis (k : Axis B a b d w) (hF : spatial B (fibres a b) F)
    (hG : spatial B (fibres a b) G) (hx : x ∈ B) :
    ∃ c : ℝ, (triad F G).V x = c • motion d w x := by
  apply parallel _ (k.nonzero _ hx)
  change motion d w x ⨯₃ ((size F G x / width F G x) •
    (gradient F x ⨯₃ gradient G x)) = 0
  rw [map_smul,cross_cross_eq_smul_sub_smul',(k.kills _ hG) _ hx,
    dotProduct_comm,(k.kills _ hF) _ hx,zero_smul,zero_smul,sub_zero,smul_zero]

lemma vertical_value (h : Data B a b) (k : Axis B a b d w) (hf : spatial B (fibres a b) f)
    (hF : spatial B (fibres a b) F) (hG : spatial B (fibres a b) G)
    (hx : x ∈ B) (hr : regular F G x) :
    D ((triad F G).V x) (gradient f) x ⬝ᵥ (triad F G).V x = radial d w f x := by
  obtain ⟨c,hc⟩ := vertical_axis k hF hG hx
  have hv : (triad F G).V x ⬝ᵥ (triad F G).V x = 1 := (axes hr).vv
  rw [hc,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul] at hv
  rw [hc,D_vec_smul,(k.kills _ hf).transport h.dom hx (hf.1 x hx),smul_dotProduct,
    dotProduct_smul,smul_eq_mul,smul_eq_mul,dotProduct_comm (w ⨯₃ gradient f x),←cross_dot]
  unfold radial
  apply (eq_div_iff (speed_positive k hx).ne').mpr
  unfold speed radius
  linear_combination ((motion d w x ⨯₃ w) ⬝ᵥ gradient f x) * hv

/-- The two horizontal trace terms written in the unnormalized basis. -/
def partTrace (F G f : Scalar) (s u v : ℝ) (x : Point) :=
  s * (s * shape f F F x) + (s/v) * ((s/v) *
    (shape f G G x - u * shape f G F x - u * (shape f F G x - u * shape f F F x)))

lemma partTrace_eq (F G f : Scalar) (x : Point) :
    D ((triad F G).X x) (gradient f) x ⬝ᵥ (triad F G).X x +
    D ((triad F G).Y x) (gradient f) x ⬝ᵥ (triad F G).Y x =
      partTrace F G f (size F G x) (tilt F G x) (width F G x) x := by
  simp only [triad,Axes.X,Axes.Y,partTrace,shape,D,map_smul,map_sub,sub_dotProduct,
    dotProduct_sub,smul_dotProduct,dotProduct_smul,smul_eq_mul]
  ring

theorem trace_value (h : Data B a b) (k : Axis B a b d w) (hf : spatial B (fibres a b) f)
    (hF : spatial B (fibres a b) F) (hG : spatial B (fibres a b) G)
    (hx : x ∈ B) (hr : regular F G x) :
    size F G x * laplacian f x =
      partTrace F G f (size F G x) (tilt F G x) (width F G x) x +
      size F G x * radial d w f x := by
  rw [←partTrace_eq,←vertical_value h k hf hF hG hx hr,lap_trace (hf.1 _ hx)]
  exact (axes hr).frame.trace (fderiv ℝ (gradient f) x).toLinearMap

end EqualMetric
end Heat.Flows
