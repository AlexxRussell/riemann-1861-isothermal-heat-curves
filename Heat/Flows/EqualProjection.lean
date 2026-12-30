module

public import Heat.Flows.EqualTrace

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace EqualMetric
open Snapshot Heat.Helmholtz Heat.Helmholtz.Fiber Quadratic Thermal FiniteHeat

variable {B : Set Point} {I : Set ℝ} {a b f g F G : Scalar} {x y d w : Point}


lemma parameters (he : gram F G x = gram F G y) :
    size F G x = size F G y ∧ tilt F G x = tilt F G y ∧ width F G x = width F G y := by
  simp only [size,tilt,ratio,width,spread,Pi.sub_apply,Pi.mul_apply,he,and_self]

theorem radial_descends (h : Data B a b) (k : Axis B a b d w) (hf : stable B (fibres a b) f) :
    descends B (fibres a b) (radial d w f) := by
  intro x hx y hy he
  obtain ⟨F,G,hF,hG,hr⟩ := h.labels x hx
  have hr' := regular_across h hF.spatial hG.spatial hx hy he hr
  have ht := trace_value h k hf.spatial hF.spatial hG.spatial hx hr
  have ht' := trace_value h k hf.spatial hF.spatial hG.spatial hy hr'
  obtain ⟨hs,hu,hv⟩ := parameters (sameGram h hF.spatial hG.spatial hx hy he)
  unfold partTrace at ht ht'
  rw [hs,hu,hv,hf.lap.spatial.2 _ hx _ hy he,
    horizontal h hf.spatial hF.spatial hF.spatial _ hx _ hy he,
    horizontal h hf.spatial hG.spatial hF.spatial _ hx _ hy he,
    horizontal h hf.spatial hF.spatial hG.spatial _ hx _ hy he,
    horizontal h hf.spatial hG.spatial hG.spatial _ hx _ hy he] at ht
  exact mul_left_cancel₀ (axes hr').pos.ne' (add_left_cancel (ht.symm.trans ht'))

def driftVector (d w : Point) (x : Point) := (speed d w x)⁻¹ • radius d w x

lemma drift_dot (d w x : Point) (f : Scalar) :
    driftVector d w x ⬝ᵥ gradient f x = radial d w f x := by
  rw [driftVector,smul_dotProduct,smul_eq_mul,radial,div_eq_inv_mul]

def inner (s u v a₁ b₁ a₂ b₂ : ℝ) :=
  (s*a₁/s)*(s*a₂) + ((s/v)*(b₁-u*a₁)/s)*((s/v)*(b₂-u*a₂))

lemma expand (k : Axis B a b d w)
    (hF : spatial B (fibres a b) F) (hG : spatial B (fibres a b) G)
    (hx : x ∈ B) (hr : regular F G x) (z : Point) :
    driftVector d w x ⬝ᵥ z = inner (size F G x) (tilt F G x) (width F G x)
      (radial d w F x) (radial d w G x) (z ⬝ᵥ gradient F x) (z ⬝ᵥ gradient G x) := by
  let V := driftVector d w x
  have h₀ : V ⬝ᵥ (triad F G).V x = 0 := by
    obtain ⟨c,hc⟩ := vertical_axis k hF hG hx
    rw [hc,dotProduct_smul,dotProduct_comm]
    simp [V,driftVector,radius,dotProduct_smul,dot_self_cross]
  have ht := (axes hr).frame.split V
  change V = blend ((triad F G).X x) ((triad F G).Y x) ((triad F G).V x)
    ((V ⬝ᵥ (triad F G).X x)/size F G x) ((V ⬝ᵥ (triad F G).Y x)/size F G x)
    (V ⬝ᵥ (triad F G).V x) at ht
  rw [h₀] at ht
  change V ⬝ᵥ z = _
  rw [ht,dotProduct_comm _ z]
  simp only [blend,triad,Axes.X,Axes.Y,inner,dotProduct_sub,dotProduct_add,
    dotProduct_smul,smul_eq_mul,zero_smul,add_zero,V,drift_dot]

end EqualMetric
end Heat.Flows
