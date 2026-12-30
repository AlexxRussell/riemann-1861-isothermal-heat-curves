module

public import Heat.Flows.Second

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Quadratic

/-! Recognition of quadratic labels. Recover the polynomial solely
from the restriction to lines and the second derivative at the origin. -/

variable {f : Scalar} {r : ℝ}

lemma OfDegreeTwo.expansion (hf : OfDegreeTwo f r) (x : Point) :
    f x = f 0 + gradient f 0 ⬝ᵥ x + (x ⬝ᵥ spatialHess f 0 *ᵥ x)/2 := by
  obtain ⟨c,hc⟩ := hf.segment 0 x
  let γ : ℝ → Point := fun t => t • x
  have hd (t : ℝ) : HasDerivAt γ x t := by
    simpa only [one_smul] using (hasDerivAt_id' t).smul_const x
  have he : f ∘ γ = fun t => f 0+t*(f x-f 0-c)+t*t*c := by
    funext t
    specialize hc t
    simp only [smul_zero,zero_add] at hc
    rw [Function.comp_apply,show γ t = t • x from rfl,hc]
    ring
  have hg (t : ℝ) : gradient f (γ t) ⬝ᵥ x = f x-f 0-c+t*(2*c) := by
    have h₁ := hf.smooth.differentiable (by decide) (γ t)
    have h₂ := h₁.hasFDerivAt.comp_hasDerivAt t (hd t)
    rw [derivative_dot h₁,he] at h₂
    have a := hasDerivAt_id' t
    exact h₂.unique ((((a.mul_const (f x-f 0-c)).const_add (f 0)).fun_add
      ((a.fun_mul a).mul_const c)).congr_deriv (by ring))
  have h₃ := Vec.dot (gradient_along hf.smooth (hd 0)) (hasDerivAt_const (0:ℝ) x)
  have h₄ : (fun t => (gradient f ∘ γ) t ⬝ᵥ x) = fun t => f x-f 0-c+t*(2*c) :=
    funext hg
  rw [h₄,dotProduct_zero,add_zero,dotProduct_comm] at h₃
  have h₅ := h₃.unique (((hasDerivAt_id' (0:ℝ)).mul_const (2*c)).const_add (f x-f 0-c))
  have h₆ := hg 0
  simp only [γ,zero_smul,one_mul,zero_mul,add_zero] at h₅ h₆
  linarith

def originForm (f : Scalar) : Form where
  A := (1/4 : ℝ) • (spatialHess f 0 + (spatialHess f 0)ᵀ)
  l := (1/2 : ℝ) • gradient f 0
  c := f 0
  symm := by rw [IsSymm,transpose_smul,transpose_add,transpose_transpose,add_comm]

theorem OfDegreeTwo.recognize (hf : OfDegreeTwo f r) : (originForm f).value = f := by
  funext x
  rw [Form.value,originForm]
  simp only [smul_mulVec,add_mulVec,dotProduct_smul,dotProduct_add,dotProduct_transpose_mulVec,
    smul_dotProduct,smul_eq_mul]
  linarith [hf.expansion x]


lemma Form.second_value (F : Form) (p : Point) : spatialHess F.value p = (2:ℝ) • F.A := by
  ext i j
  have hd := hasDerivAt_update p j (p j)
  have h₁ := gradient_along F.smooth hd
  rw [Function.update_eq_self] at h₁
  have h₂ : HasDerivAt (gradient F.value ∘ Function.update p j)
      (((2:ℝ) • F.A) *ᵥ Pi.single j 1) (p j) := by
    rw [smul_mulVec,show gradient F.value = fun x => (2:ℝ) • F.U x from funext F.grad]
    exact ((Vec.mul F.A hd).add_const F.l).const_smul (2:ℝ)
  simpa using congrFun (h₁.unique h₂) i

theorem Form.degree (F : Form) : OfDegreeTwo F.value (2*trace F.A) := by
  refine ⟨F.smooth,fun p => ?_,fun p q => ?_⟩
  · rw [lap_second,F.second_value,trace_smul,smul_eq_mul]
  refine ⟨(q-p) ⬝ᵥ F.A *ᵥ (q-p),fun t => ?_⟩
  simp only [Form.value,mulVec_add,mulVec_sub,mulVec_smul,add_dotProduct,dotProduct_add,
    sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,smul_eq_mul]
  ring

theorem degree_iff (g : Scalar) :
    (∃ s, OfDegreeTwo g s) ↔ ∃ G : Form, G.value = g := by
  constructor
  · rintro ⟨_,hg⟩
    exact ⟨_,hg.recognize⟩
  rintro ⟨G,rfl⟩
  exact ⟨_,G.degree⟩

end Quadratic
end Heat.Flows
