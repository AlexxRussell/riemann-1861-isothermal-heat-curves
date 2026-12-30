module

public import Heat.Helmholtz.JetAtlas
public import Mathlib.Analysis.Analytic.Polynomial

@[expose] public section

/-! Joint real analyticity of the two polynomial families and the first two parameter derivatives. -/

noncomputable section
namespace Heat.Helmholtz.ScalarJet
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs atPoint diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line


open Conic Polynomial
open scoped Polynomial

open Cylinder (Spec Data)
variable {s : Spec} {p : Point} {r t : Scalar} {G H : ℝ → ℝ} {U B : Set Point}


variable {ι : Type*}

def varying [Fintype ι] (q : ι → RingC) (A : ι → Scalar) (x : Point) :=
  ∑ i, C (A i x : ℂ) * q i

lemma varying_eq [Fintype ι] {A : ι → Scalar} {H : ι → germs p}
    (ha : Realizes A H) (q : ι → RingC) :
    varying q A p = restrictSymbol q H := by
  apply Finset.sum_congr rfl
  intro i _
  obtain ⟨h,he⟩ := ha i
  rw [he]
  rfl

lemma varying_derivative [Fintype ι] (q : ι → RingC) (A : ι → Scalar) :
    derivativeFamily (varying q A) = varying (fun i => derivative (q i)) A := by
  funext x
  simp only [derivativeFamily,varying,derivative_sum,derivative_C_mul]

lemma smooth_varying [Fintype ι] (q : ι → RingC) {A : ι → Scalar}
    (h : ∀ x ∈ U, ∀ i, AnalyticAt ℝ (A i) x) : smooth U (varying q A) := by
  intro x hx z
  have he : test (varying q A) =
      fun t => ∑ i, (A i t.1 : ℂ) * (q i).eval t.2 := by
    funext t
    change evalRingHom t.2 (∑ i, C (A i t.1 : ℂ) * q i) = _
    simp only [map_sum,coe_evalRingHom,eval_mul,eval_C]
  rw [he]
  apply Finset.analyticAt_fun_sum
  intro i _
  have ha : AnalyticAt ℝ (fun t : Point × ℂ => A i t.1) (x,z) :=
    (h x hx i).comp (ContinuousLinearMap.fst ℝ Point ℂ |>.analyticAt _)
  exact ((Complex.ofRealCLM.analyticAt _).comp ha).mul
    ((ContinuousLinearMap.snd ℝ Point ℂ |>.analyticAt _).aeval_polynomial (q i))

def poly (s : Spec) (r : Scalar) (G : ℝ → ℝ) :=
  varying (extend coord) (squareFn s r G)
def rad (s : Spec) (r : Scalar) (G : ℝ → ℝ) :=
  varying (extend (extend coord)) (cubeFn s r G)

lemma Solution.poly_eq (h : Solution s r G p) :
    poly s r G p = P s.η (coupling h.field h.field) := varying_eq (square_at h) _

lemma Solution.rad_eq (h : Solution s r G p) :
    rad s r G p = R s.η (coupling h.field h.field) := varying_eq (cube_at h) _

lemma family (h : ∀ x ∈ U, Solution s r G x) : Family U (poly s r G) (rad s r G) := by
  have h₁ (x) (hx : x ∈ U) (i) : AnalyticAt ℝ (squareFn s r G i) x :=
    (square_at (h x hx) i).choose
  have h₂ (x) (hx : x ∈ U) (i) : AnalyticAt ℝ (cubeFn s r G i) x :=
    (cube_at (h x hx) i).choose
  refine ⟨smooth_varying _ h₁,smooth_varying _ h₂,?_,?_,?_⟩
  · rw [poly,varying_derivative]
    exact smooth_varying _ h₁
  · rw [poly,varying_derivative,varying_derivative]
    exact smooth_varying _ h₁
  intro x hx z hz
  unfold common derivativeFamily at hz
  rw [(h x hx).poly_eq] at hz ⊢
  exact (h x hx).short z hz.2 hz.1

end Heat.Helmholtz.ScalarJet
