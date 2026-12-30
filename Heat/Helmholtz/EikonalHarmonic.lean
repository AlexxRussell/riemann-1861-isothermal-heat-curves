module

public import Heat.Helmholtz.EikonalCovector

@[expose] public section

/-! A local primitive of a traceless symmetric analytic field is harmonic and hence analytic. -/

noncomputable section
namespace Heat.Helmholtz.Elliptic
open Flows Real Matrix Set Filter
open scoped Topology ContDiff ComplexConjugate

open Null (germs diff)
open Line (evaluate)

open Umbilic (Vec)
open Line (pack)

variable {p : Point} {f : Scalar} {A : Point → Point} {U : Vec p}

lemma coord_value (hf : HasFDerivAt f (covector (A p)) p) (i : Fin 3) :
    coordinate i f p = A p i := by
  exact (partial_at hf.differentiableAt i).deriv.trans (by
    rw [hf.fderiv,covector_apply]; simp)

lemma coord_smooth (ha : AnalyticAt ℝ A p)
    (hf : ∀ᶠ x in 𝓝 p, HasFDerivAt f (covector (A x)) x) : ContDiffAt ℝ 2 f p := by
  rw [show (2 : WithTop ℕ∞) = 1+1 from rfl]
  exact contDiffAt_succ_iff_hasFDerivAt.mpr ⟨covector ∘ A,⟨_,hf,fun _ h => h⟩,
    (analytic_form ha).contDiffAt⟩

lemma coord_twice (ha : AnalyticAt ℝ A p)
    (hf : ∀ᶠ x in 𝓝 p, HasFDerivAt f (covector (A x)) x) (i : Fin 3) :
    coordinate i (coordinate i f) p = D (axis i) A p i := by
  have he : coordinate i f =ᶠ[𝓝 p] fun x => A x i := hf.mono fun _ h => coord_value h i
  exact (partial_at (partial_at_diff (coord_smooth ha hf) i) i).deriv.trans
    ((D_congr (axis i) he).trans (D_coord (axis i) ha i))

lemma harmonic {B : Set Point} (ho : IsOpen B) (ha : AnalyticOnNhd ℝ A B)
    (ht : ∀ x ∈ B, traceless A x) (hf : ∀ x ∈ B, HasFDerivAt f (covector (A x)) x) :
    EigenOn B f 0 := by
  have hh (x) (hx : x ∈ B) : ∀ᶠ y in 𝓝 x, HasFDerivAt f (covector (A y)) y :=
    (ho.eventually_mem hx).mono hf
  refine ⟨fun x hx => (coord_smooth (ha x hx) (hh x hx)).contDiffWithinAt,fun x hx => ?_⟩
  simp only [laplacian,Pi.add_apply,coord_twice (ha x hx) (hh x hx),zero_mul]
  exact ht x hx

theorem local_primitive (ha : AnalyticAt ℝ A p) (hs : ∀ᶠ x in 𝓝 p, symmetric A x)
    (ht : ∀ᶠ x in 𝓝 p, traceless A x) :
    ∃ f : Scalar, AnalyticAt ℝ f p ∧ gradient f =ᶠ[𝓝 p] A := by
  obtain ⟨r,hr,he⟩ := Metric.mem_nhds_iff.mp (ha.eventually_analyticAt.and (hs.and ht))
  let B := Metric.ball p r
  have ha' : AnalyticOnNhd ℝ A B := fun _ h => (he h).1
  obtain ⟨f,hf⟩ := potential Metric.isOpen_ball (convex_ball p r) ha' (fun _ h => (he h).2.1)
  have hg := harmonic Metric.isOpen_ball ha' (fun _ h => (he h).2.2) hf
  refine ⟨f,Reg.eigen_analytic Metric.isOpen_ball hg p (Metric.mem_ball_self hr),?_⟩
  filter_upwards [Metric.ball_mem_nhds p hr] with y hy
  exact funext (coord_value (hf y hy))

end Heat.Helmholtz.Elliptic
