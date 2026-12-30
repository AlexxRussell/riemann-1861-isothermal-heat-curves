module

public import Heat.Helmholtz.CylinderAtlas

@[expose] public section

/-! Neither the profile curvature nor the coefficient of the second mode can vanish on a subregion. -/

noncomputable section
namespace Heat.Helmholtz.Cylinder
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Fiber.Envelope (shear shear_ana shear_grad Coefficient factor_scalar scalar_profile open_label)


structure Region (s : Spec) (B U : Set Point) (a b c : Scalar) (G : ℝ → ℝ) : Prop where
  triple : Triple B a b c s.μ s.ν s.σ
  dom : IsOpen B
  conn : IsPreconnected B
  varying : ¬ Constant B c
  active : Active B a c
  patch : IsOpen U
  sub : U ⊆ B
  reg : ∀ x ∈ U, regular a b x
  profile : s.Profile U a b c G

namespace Region

variable {s : Spec} {B U : Set Point} {a b c : Scalar} {G : ℝ → ℝ} {x : Point}
  (h : Region s B U a b c G)

include h

lemma ha (hx : x ∈ U) : AnalyticAt ℝ a x :=
  Reg.eigen_analytic h.dom h.triple.first _ (h.sub hx)
lemma hb (hx : x ∈ U) : AnalyticAt ℝ b x :=
  Reg.eigen_analytic h.dom h.triple.second _ (h.sub hx)
lemma hc (hx : x ∈ U) : AnalyticAt ℝ c x :=
  Reg.eigen_analytic h.dom h.triple.third _ (h.sub hx)
lemma hr (hx : x ∈ U) : AnalyticAt ℝ (shear a b s.k) x :=
  shear_ana (h.ha hx) (h.hb hx) _
lemma hg (hx : x ∈ U) : AnalyticAt ℝ G (shear a b s.k x) :=
  h.profile.1 _ (mem_image_of_mem _ hx)

lemma identity (hx : x ∈ U) :
    c =ᶠ[𝓝 x] shear (G ∘ shear a b s.k) b s.d :=
  (h.patch.eventually_mem hx).mono fun _ hy => (h.profile.2 _ hy).1

lemma grad (hx : x ∈ U) :
    let t := deriv G (shear a b s.k x)
    gradient c x = t • gradient a x + (s.d+s.k*t) • gradient b x := by
  dsimp only
  rw [grad_congr (h.identity hx),shear_grad ((h.hg hx).comp (h.hr hx)) (h.hb hx),
    Weighted.grad_scalar (h.hr hx).differentiableAt (h.hg hx).differentiableAt,
    shear_grad (h.ha hx) (h.hb hx),smul_add,smul_smul,add_assoc,←add_smul]
  congr 2
  ring

lemma slope_varies (hx : x ∈ U) (t : ℝ) :
    ¬ ∀ᶠ y in 𝓝 x, deriv G (shear a b s.k y) = t := by
  intro he
  apply no_fixed_gradient h.triple h.dom h.conn (h.sub hx) (h.reg _ hx) h.varying t (s.d+s.k*t)
  filter_upwards [h.patch.eventually_mem hx,he] with y hy he
  exact he ▸ h.grad hy

lemma curved (hx : x ∈ U) :
    ∃ᶠ y in 𝓝 x, deriv (deriv G) (shear a b s.k y) ≠ 0 := by
  intro hz
  apply h.slope_varies hx (deriv G (shear a b s.k x))
  apply constant_germ (F := deriv G ∘ shear a b s.k)
  filter_upwards [h.patch.eventually_mem hx,hz] with y hy hz
  have hg := (h.hg hy).deriv
  have hr := h.hr hy
  refine ⟨hg.comp hr,fun u => ?_⟩
  rw [D_grad _ (hg.comp hr),Weighted.grad_scalar hr.differentiableAt hg.differentiableAt,
    not_ne_iff.mp hz,zero_smul,zero_dotProduct]

lemma forces (hx : x ∈ U) (hk : s.η = 0) : s.δ ≠ 0 := by
  intro hd
  have hk' := (mul_eq_zero.mp hk).resolve_right (sub_ne_zero.mpr h.triple.distinct.1.symm)
  have hd' := (mul_eq_zero.mp hd).resolve_right (sub_ne_zero.mpr h.triple.distinct.2.2.symm)
  have he : Coefficient B a b c s.k s.d := by
    apply Fiber.Envelope.local_coefficient h.dom h.conn (h.sub hx)
      (Reg.eigen_analytic h.dom h.triple.first) (Reg.eigen_analytic h.dom h.triple.second)
      (Reg.eigen_analytic h.dom h.triple.third)
    refine ⟨G,h.hg hx,?_⟩
    filter_upwards [h.identity hx] with y hy
    simp only [shear,hy,Function.comp_apply]
    ring
  obtain ⟨y,hy,hr⟩ := h.active
  have h₀ := he y hy
  rw [hk',hd'] at h₀
  have hs (f : Scalar) : shear f b 0 = f := by funext z; simp [shear]
  rw [neg_zero,hs,hs] at h₀
  exact hr h₀

lemma forcing (hx : x ∈ U) : ∃ᶠ y in 𝓝 x, s.Q G (shear a b s.k y) ≠ 0 := by
  intro hz
  by_cases hk : s.η = 0
  · have he := not_ne_iff.mp hz.self_of_nhds
    exact (h.forces hx hk) (by simpa [Spec.Q,hk] using he)
  apply h.slope_varies hx (s.δ/s.η)
  filter_upwards [hz] with y hy
  rw [eq_div_iff hk,mul_comm]
  exact (sub_eq_zero.mp (not_ne_iff.mp hy)).symm

end Region

end Heat.Helmholtz.Cylinder
