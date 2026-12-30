module

public import Heat.Flows.SurfaceNormalize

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

namespace Surface
variable {g w c d : ℝ → ℝ} {P Q R T : Labels → ℝ} {y : Point}
open Heat.Helmholtz.Fiber.Envelope

def angular (g w d : ℝ → ℝ) (q : Labels) : Labels := ![g (q 0),d (q 1)/w (q 0)]

lemma Normalized.line (h : Normalized B a b g w d) :
    LineChart B a b Transnormal.axis vertical (angular g w d) 0 := by
  refine ⟨h.dom,h.first,h.second,h.reg,?_,h.varies⟩
  intro y hy
  refine ⟨gradient b y ⬝ᵥ gradient b y,?_,?_⟩
  · apply three_coords <;>
      simp only [Transnormal.axis,gram,vertical,Split.last,cons_val,Pi.add_apply,Pi.smul_apply,
        smul_eq_mul,h.unit _ hy,h.perpendicular _ hy,mul_zero,add_zero,zero_add,mul_one]
  have hh : laplacian b y = d (b y) / w (a y) :=
    (eq_div_iff (h.nonzero _ hy)).mpr ((mul_comm _ _).trans (h.equation _ hy))
  rw [Pi.zero_apply,smul_zero,add_zero,Heat.Flows.drift,pair,h.drift _ hy,hh]
  rfl

lemma active_time (h : Frame B a b g) (hu : Snapshot.System B I a b u) (hx : x ∈ B)
    (hl : Good (a '' B) I L) (hm : Good (a '' B) I M)
    (he : Snapshot.Agrees B I u (profile a b L M)) : ∃ t ∈ I, M t (a x) ≠ 0 := by
  have hn : gradient a x ≠ 0 := by
    intro hz
    have hw := h.unit _ hx
    rw [hz,zero_dotProduct] at hw
    exact zero_ne_one hw
  by_contra! hh
  apply no_span_line hn _ (hu.spans _ hx)
  intro t ht
  refine ⟨deriv (L t) (a x) + b x * deriv (M t) (a x),?_⟩
  rw [value_gradient (h.first _ hx) (h.second _ hx) (hl.spatial _ ht _ (mem_image_of_mem a hx))
    (hm.spatial _ ht _ (mem_image_of_mem a hx)) ((he t ht).eventuallyEq_of_mem (h.dom.mem_nhds hx)),
    hh _ ht,zero_smul,add_zero]

lemma evaluate (hl : AnalyticAt ℝ (L t) (p 0)) (hm : AnalyticAt ℝ (M t) (p 0))
    (g w d : ℝ → ℝ) :
    LineChart.reduce Transnormal.axis (angular g w d) (affine L M t) p =
      radial g (L t) (p 0) + p 1 * radial g (M t) (p 0) + d (p 1) / w (p 0) * M t (p 0) := by
  obtain ⟨he,hf⟩ := affine_jet hl hm (g (p 0)) (d (p 1)/w (p 0))
  unfold LineChart.reduce Split.affine angular
  rw [he,hf]
  simp only [Transnormal.axis,radial,dot₃,cons_val]
  ring

lemma extract {r l m e α β : ℝ} (hw : w r ≠ 0) (hm : m ≠ 0)
    (he : l + s*e = α + s*β + d s / w r * m) :
    d s = (w r * (e-β)/m) * s + w r * (l-α)/m := by
  field_simp
  field_simp at he
  linear_combination -he

end Surface
end Transnormal
end Heat.Flows
