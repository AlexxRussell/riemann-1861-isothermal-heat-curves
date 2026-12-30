module

public import Heat.Flows.TransOrthogonal
public import Heat.Flows.SnapshotKilling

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

/-- Coordinates with unit first gradient, orthogonality and a varying
tangential speed. The second drift is initially unrestricted. -/
structure Frame (B : Set Point) (a b : Scalar) (g : ℝ → ℝ) : Prop where
  dom : IsOpen B
  first : AnalyticOnNhd ℝ a B
  second : AnalyticOnNhd ℝ b B
  reg : ∀ y ∈ B, regular a b y
  unit : ∀ y ∈ B, gradient a y ⬝ᵥ gradient a y = 1
  perpendicular : ∀ y ∈ B, gradient a y ⬝ᵥ gradient b y = 0
  drift : ∀ y ∈ B, laplacian a y = g (a y)
  analytic : AnalyticOnNhd ℝ g (a '' B)
  varies : ∀ U ⊆ B, IsOpen U → ∀ y ∈ U, arcRank a b U y = 2

def width (b : Scalar) (y : Point) := gradient b y ⬝ᵥ gradient b y

lemma Frame.variation (h : Frame B a b g) (hx : x ∈ B) (hv : ∀ᶠ y in 𝓝 x,
    a y = a x → b y = b x → width b y = width b x) : False := by
  obtain ⟨U,ho,_,hu,hs⟩ := neighborhood_ball
    ((show ∀ᶠ y in 𝓝 x, y ∈ B from h.dom.mem_nhds hx).and hv)
  have hub : U ⊆ B := fun _ hy => (hs _ hy).1
  have hz (y) (hy : y ∈ arc a b U x) : gram a b y = gram a b x := by
    obtain ⟨hm,ha,hb⟩ := on_arc hy
    have he := (hs _ hm).2 ha hb
    unfold width at he
    rw [gram,gram,h.unit _ (hub hm),h.unit _ hx,h.perpendicular _ (hub hm),
      h.perpendicular _ hx,show gradient b y ⬝ᵥ gradient b y = _ from he]
  have hr := h.varies _ hub ho x hu
  have hk : arcRank a b U x = 1 := rankOn_one (fun _ hy _ hz' => (hz _ hy).trans (hz _ hz').symm)
  omega

lemma Frame.compare (h : Frame B a b g) (hx : x ∈ B) {l : ℝ}
    (he : ∀ᶠ y in 𝓝 x, a y = a x → b y = b x → t * width b y + s = l) :
    t = 0 ∧ s = l := by
  have hz := he.self_of_nhds rfl rfl
  have ht : t = 0 := by
    by_contra hn
    apply h.variation hx
    filter_upwards [he] with y hy h₁ h₂
    exact mul_left_cancel₀ hn (add_right_cancel ((hy h₁ h₂).trans hz.symm))
  exact ⟨ht,by simpa [ht] using hz⟩

lemma Frame.openLabel (h : Frame B a b g) (hx : x ∈ B) : OpenLabel b x := by
  refine ⟨(h.second _ hx).continuousAt,fun P hP => ?_⟩
  exact (open_label 1 (pair a b x)).recover P
    (recover_identity (P := fun q => P (q 1)) (h.first _ hx) (h.second _ hx) (h.reg _ hx) hP)

lemma Frame.normal (h : Frame B a b g) (hx : x ∈ B) (hf : AnalyticAt ℝ F (pair a b x)) :
    fderiv ℝ (F ∘ pair a b) x (gradient a x) = step e₁ F (pair a b x) := by
  have hd := (h.first _ hx).differentiableAt
  have he := (h.second _ hx).differentiableAt
  rw [derivative_dot (hf.differentiableAt.comp x (pair_diff hd he)),
    grad_chain hd he hf.differentiableAt,add_dotProduct,smul_dotProduct,smul_dotProduct,
    dotProduct_comm (gradient b x),h.unit _ hx,h.perpendicular _ hx]
  simp [step]

lemma Frame.normal_label (h : Frame B a b g) (hx : x ∈ B) (hf : AnalyticAt ℝ F (pair a b x))
    (hz : ∀ᶠ y in 𝓝 x, step e₁ F (pair a b y) = 0) :
    LocalProfile b (F ∘ pair a b) x := by
  have he := recover_identity (P := fun q => step e₁ F q = 0)
    (h.first _ hx) (h.second _ hx) (h.reg _ hx) hz
  obtain ⟨δ,hd,hs⟩ := Metric.mem_nhds_iff.mp (hf.eventually_analyticAt.and he)
  let D := Metric.ball (pair a b x) δ
  have ha : AnalyticOnNhd ℝ F D := fun _ hy => (hs hy).1
  have ha₀ : Split.axis 0 = e₁ := by funext i; fin_cases i <;> simp [Split.axis,e₁]
  obtain ⟨φ,hφ,hp⟩ := Split.factor Metric.isOpen_ball (convex_ball _ _).isPreconnected
    (show (1:Fin 2) ≠ 0 by decide) ha (fun _ hy => by rw [ha₀]; exact (hs hy).2)
  refine ⟨φ,hφ _ (mem_proj 1 (show pair a b x ∈ D from Metric.mem_ball_self hd)),?_⟩
  have hc := pair_continuous (h.first _ hx).continuousAt (h.second _ hx).continuousAt
  exact (hc.eventually (Metric.ball_mem_nhds _ hd)).mono fun _ hq => hp _ hq

end Surface
end Transnormal
end Heat.Flows
