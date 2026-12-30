module

public import Heat.Helmholtz.RegularPlane

@[expose] public section

/-! Exact profile equations in rank three. One normal component
parametrizes the full Hessian, and the affine height contributes the
zeroth-order part of the reduced Helmholtz equation. -/

noncomputable section
namespace Heat.Helmholtz.Fiber
open Flows Real Matrix Set Filter MeasureTheory
open scoped Topology ContDiff


structure PlaneSystem (a b : Scalar) (i : Fin 3) (x : Point)
    (N : Labels → Point) (A : Labels → ℝ) (W : Labels → Labels) : Prop
    extends NormalizedPlane a b i x N A where
  drift_eq : ∀ᶠ y in 𝓝 x, drift a b y = W (pair a b y)

def PlaneEquation (i : Fin 3) (N : Labels → Point) (A : Labels → ℝ)
    (W : Labels → Labels) (F : Labels → ℝ) (μ : ℝ) (z : Labels) : Prop :=
  normal F z = normal F z i • N z ∧
  normal F z i * A z + fderiv ℝ F z (W z) = μ*F z

variable {a b c : Scalar} {i : Fin 3} {x : Point} {N : Labels → Point}
    {A F : Labels → ℝ} {W : Labels → Labels} {μ : ℝ}

namespace PlaneSystem

lemma near (h : PlaneSystem a b i x N A W) : ∀ᶠ y in 𝓝 x, PlaneSystem a b i y N A W := by
  filter_upwards [h.toNormalizedPlane.near,eventually_eventually_nhds.mpr h.drift_eq]
    with y hy he
  exact ⟨hy,he⟩

lemma hessian (h : PlaneSystem a b i x N A W) (hf : AnalyticAt ℝ F (pair a b x))
    (he : ∀ᶠ y in 𝓝 x, laplacian (F ∘ pair a b) y = μ*F (pair a b y)) :
    normal F (pair a b x) = normal F (pair a b x) i • N (pair a b x) := by
  obtain ⟨U,hU,ho,hx⟩ := mem_nhds_iff.mp (h.near.and he)
  let z := pair a b x
  have hz : ∀ y ∈ arc a b U x, normal F z ⬝ᵥ gram a b y =
      μ*F z - fderiv ℝ F z (W z) := by
    intro y hy
    obtain ⟨h',he'⟩ := hU (on_arc hy).1
    have hq : pair a b y = z := pair_eq_iff.mpr (on_arc hy).2
    have hf' : AnalyticAt ℝ F (pair a b y) := hq.symm ▸ hf
    rw [lap_chain h'.aa.contDiffAt h'.ab.contDiffAt hf'.contDiffAt,
      h'.drift_eq.self_of_nhds,hq] at he'
    exact eq_sub_of_add_eq he'
  obtain ⟨h₁,h₂,_⟩ := normal_jets ho (fun _ hy => (hU hy).1.aa)
    (fun _ hy => (hU hy).1.ab) hz (mem_arc _ _ hx)
  have hp : wedge a b x ⨯₃ normal F z = 0 := by
    rw [wedge,cross_cross_eq_smul_sub_smul,dotProduct_comm _ (normal F z),
      dotProduct_comm _ (normal F z),h₁,h₂,zero_smul,zero_smul,sub_self]
  obtain ⟨r,hr⟩ := parallel hp h.nonzero
  change normal F z = normal F z i • _
  rw [hr,h.direction_eq,Pi.smul_apply,smul_eq_mul,smul_smul,mul_assoc,
    mul_inv_cancel₀ h.pivot,mul_one]

lemma expression (h : PlaneSystem a b i x N A W) (hf : AnalyticAt ℝ F (pair a b x))
    (hn : normal F (pair a b x) = normal F (pair a b x) i • N (pair a b x)) :
    let q := pair a b x
    laplacian (F ∘ pair a b) x =
      normal F q i * A q + fderiv ℝ F q (W q) := by
  dsimp
  rw [lap_chain h.aa.contDiffAt h.ab.contDiffAt hf.contDiffAt,h.drift_eq.self_of_nhds]
  congr 1
  conv => lhs; rw [hn,smul_dotProduct,h.equation]
  rfl

theorem equivalence (h : PlaneSystem a b i x N A W) (hf : AnalyticAt ℝ F (pair a b x)) :
    (∀ᶠ y in 𝓝 x, laplacian (F ∘ pair a b) y = μ*F (pair a b y)) ↔
      ∀ᶠ q in 𝓝 (pair a b x), PlaneEquation i N A W F μ q := by
  constructor
  · intro he
    apply h.toSubmersion.recover
    filter_upwards [h.near,h.toSubmersion.pair_cont.eventually hf.eventually_analyticAt,
      eventually_eventually_nhds.mpr he] with y hy hyf hye
    have hh := hy.hessian hyf hye
    exact ⟨hh,(hy.expression hyf hh).symm.trans hye.self_of_nhds⟩
  intro he
  filter_upwards [h.near,h.toSubmersion.pair_cont.eventually hf.eventually_analyticAt,
    h.toSubmersion.pair_cont.eventually he] with y hy hyf hye
  exact (hy.expression hyf hye.1).trans hye.2

lemma mode (h : PlaneSystem a b i x N A W)
    (ha : Basic (tangent a b) x c) (he : ∀ᶠ y in 𝓝 x, laplacian c y = μ*c y) :
    ∃ F, AnalyticAt ℝ F (pair a b x) ∧ c =ᶠ[𝓝 x] F ∘ pair a b ∧
      ∀ᶠ q in 𝓝 (pair a b x), PlaneEquation i N A W F μ q := by
  obtain ⟨F,hF,hf⟩ := h.toSubmersion.factor ha
  refine ⟨F,hF,hf,(h.equivalence hF).mp ?_⟩
  filter_upwards [he,eventually_eventually_nhds.mpr hf] with y hy hy'
  rw [← lap_congr hy',hy,hy'.self_of_nhds]
  rfl

end PlaneSystem

end Heat.Helmholtz.Fiber
