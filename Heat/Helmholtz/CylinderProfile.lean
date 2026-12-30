module

public import Heat.Helmholtz.CylinderAccess

@[expose] public section

/-! A global one-variable profile and its scalar energy equation on each connected coordinate domain. -/

noncomputable section
namespace Heat.Helmholtz.Cylinder
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Fiber.Envelope (shear shear_ana shear_grad Coefficient factor_scalar scalar_profile open_label)


structure Spec where
  μ : ℝ
  ν : ℝ
  σ : ℝ
  k : ℝ
  d : ℝ

namespace Spec

def flip (s : Spec) : Spec := ⟨s.σ,s.ν,s.μ,-s.d,-s.k⟩
def η (s : Spec) := s.k * (s.ν-s.μ)
def δ (s : Spec) := s.d * (s.σ-s.ν)
def Q (s : Spec) (G : ℝ → ℝ) (t : ℝ) := s.δ - s.η * deriv G t
def rhs (s : Spec) (G : ℝ → ℝ) (t : ℝ) := s.σ * G t - s.μ*t*deriv G t

def Energy (s : Spec) (r b : Scalar) (G : ℝ → ℝ) (x : Point) : Prop :=
  deriv (deriv G) (r x) * speedSq r x = s.rhs G (r x) + s.Q G (r x) * b x

def Profile (s : Spec) (U : Set Point) (a b c : Scalar) (G : ℝ → ℝ) : Prop :=
  let r := shear a b s.k
  AnalyticOnNhd ℝ G (r '' U) ∧ ∀ x ∈ U, c x = G (r x) + s.d * b x ∧ s.Energy r b G x

def OnRegions (s : Spec) (B : Set Point) (a b c : Scalar) : Prop :=
  ∀ U : Set Point, IsOpen U → IsPreconnected U → U ⊆ B → (∀ x ∈ U, regular a b x) →
    ∃ G, s.Profile U a b c G

end Spec

variable {s : Spec} {U B : Set Point} {a b c r : Scalar} {x : Point} {G : ℝ → ℝ}

lemma lap_shear (ha : AnalyticAt ℝ a x) (hb : AnalyticAt ℝ b x) (k : ℝ) :
    laplacian (shear a b k) x = laplacian a x + k * laplacian b x := by
  change laplacian (fun y => a y + k*b y) x = _
  simpa only [one_mul,add_zero] using lap_affine ha.contDiffAt hb.contDiffAt 1 k 0

lemma lap_label (h : Triple B a b c s.μ s.ν s.σ) (ho : IsOpen B) (hx : x ∈ B) :
    laplacian (shear a b s.k) x = s.μ * shear a b s.k x + s.η * b x := by
  rw [lap_shear (Reg.eigen_analytic ho h.first _ hx) (Reg.eigen_analytic ho h.second _ hx),
    h.first.2 x hx,h.second.2 x hx,Spec.η,shear]
  ring

lemma energy (h : Triple B a b c s.μ s.ν s.σ) (ho : IsOpen B) (hx : x ∈ B)
    (hg : AnalyticAt ℝ G (shear a b s.k x))
    (he : shear c b (-s.d) =ᶠ[𝓝 x] G ∘ shear a b s.k) :
    s.Energy (shear a b s.k) b G x := by
  have hr := shear_ana (Reg.eigen_analytic ho h.first _ hx) (Reg.eigen_analytic ho h.second _ hx) s.k
  have hl := lap_congr he
  rw [lap_shear (Reg.eigen_analytic ho h.third _ hx) (Reg.eigen_analytic ho h.second _ hx),
    Weighted.lap_scalar hr.contDiffAt hg.contDiffAt,lap_label h ho hx,
    h.third.2 x hx,h.second.2 x hx] at hl
  have h₀ : c x + (-s.d)*b x = G (shear a b s.k x) := he.eq_of_nhds
  unfold Spec.Energy Spec.rhs Spec.Q Spec.δ speedSq
  linear_combination -hl + s.σ * h₀

theorem regions (h : Triple B a b c s.μ s.ν s.σ) (ho : IsOpen B)
    (he : Coefficient B a b c s.k s.d) : s.OnRegions B a b c := by
  intro U hU hc hu hn
  have ha := fun (y : Point) (hy : y ∈ U) => shear_ana (Reg.eigen_analytic ho h.first _ (hu hy))
    (Reg.eigen_analytic ho h.second _ (hu hy)) s.k
  have hb := fun (y : Point) (hy : y ∈ U) => shear_ana (Reg.eigen_analytic ho h.third _ (hu hy))
    (Reg.eigen_analytic ho h.second _ (hu hy)) (-s.d)
  have hr := fun (y : Point) (hy : y ∈ U) => (regular_iff h ho (hu hy) he).mp (hn y hy)
  obtain ⟨G,hG,hG'⟩ := factor_scalar hU hc ha hr hb (fun _ hy => he _ (hu hy))
  refine ⟨G,hG,?_⟩
  intro y hy
  refine ⟨?_,energy h ho (hu hy) (hG _ (mem_image_of_mem _ hy)) ((hU.eventually_mem hy).mono hG')⟩
  rw [←hG' y hy,shear]
  ring

end Heat.Helmholtz.Cylinder
