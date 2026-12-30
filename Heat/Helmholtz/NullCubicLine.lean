module

public import Heat.Helmholtz.NullCubicRoot
public import Heat.Helmholtz.CubicGeometry

@[expose] public section

/-! The irreducible cubic lies on the constant-line branch and violates the extra slope equation everywhere. -/

noncomputable section
namespace Heat.Helmholtz.Null
open Flows Real Matrix Set Filter
open scoped Topology ContDiff Matrix


open Complex
open scoped ComplexConjugate
open Bivariate (step step_analytic step_second)


open Hol Hol.Cube

variable {x : Point} {B : Set Point} {h : ℂ → ℂ} {c : ℝ}

structure CubicLine (a b g : Scalar) (x : Point) : Prop where
  graph : g =ᶠ[𝓝 x] cubicGraph ∘ pair a b
  invertible : detH cubicGraph (pair a b x) = -4
  nonzero : E a x ≠ 0
  root : ∀ᶠ y in 𝓝 x, polynomial a b cubicGraph y = 0
  null : ∀ᶠ y in 𝓝 x, hermitian a b cubicGraph y = 0
  fails : wirtinger (slope a b) x ≠ 0

theorem cubic_line (c : ℝ) (ha : AnalyticAt ℂ h (Hol.proj x)) (hn : deriv h (Hol.proj x) ≠ 0) :
    CubicLine (inputA h) (inputB c h) (outC c h) x := by
  refine ⟨EventuallyEq.rfl,cubic_det _,?_,(near_analytic ha).mono fun _ hy => cubic_root c hy,
    (near_analytic ha).mono fun _ hy => cubic_null c hy,cubic_extra_ne c ha hn⟩
  rw [inputA,E_first ha]
  exact mul_ne_zero (ofReal_ne_zero.mpr (Real.exp_ne_zero _)) (by simpa using hn)

lemma cubic_noncharacteristic (hc : c ≠ 0) (ha : AnalyticAt ℂ h (Hol.proj x))
    (hn : deriv h (Hol.proj x) ≠ 0) (hx : inputA h x ≠ 0) :
    Noncharacteristic (inputA h) (inputB c h) x := by
  intro he
  have h₀ : tangent (inputA h) (inputB c h) x 0 = 0 := by simpa using congrArg Complex.re he
  have h₁ : tangent (inputA h) (inputB c h) x 1 = 0 := by simpa using congrArg Complex.im he
  have hw : gradient (inputA h) x 2 = inputA h x := by
    rw [ga ha,first_value]
    rfl
  have hd : gradient (inputA h) x ⬝ᵥ tangent (inputA h) (inputB c h) x = 0 := dot_self_cross _ _
  rw [dot₃,h₀,h₁,hw,mul_zero,mul_zero,zero_add,zero_add] at hd
  have h₂ := (mul_eq_zero.mp hd).resolve_left hx
  apply submersion hc ha hn
  change tangent (inputA h) (inputB c h) x = 0
  ext i
  fin_cases i
  · exact h₀
  · exact h₁
  exact h₂

theorem cubic_ordinary (ho : IsOpen B) (hb : IsPreconnected B) (he : B.Nonempty)
    (hc : c ≠ 0) (ha : ∀ x ∈ B, AnalyticAt ℂ h (Hol.proj x))
    (hn : ∀ x ∈ B, deriv h (Hol.proj x) ≠ 0) :
    (∀ x ∈ B, CubicLine (inputA h) (inputB c h) (outC c h) x) ∧
      Generic B (Noncharacteristic (inputA h) (inputB c h)) := by
  obtain ⟨x,hx⟩ := he
  have hs : HasNonzero B (inputA h) := by
    by_contra hz
    have he : inputA h =ᶠ[𝓝 x] fun _ => 0 := (ho.eventually_mem hx).mono (zero_on hz)
    apply (cubic_line c (ha x hx) (hn x hx)).nonzero
    rw [E,D_congr _ he,D_congr _ he]
    simp
  have h₀ : AnalyticOnNhd ℝ (inputA h) B := fun _ hy => mode_analytic _ _ (ha _ hy)
  exact ⟨fun _ hy => cubic_line c (ha _ hy) (hn _ hy),(generic_nonzero ho hb h₀ hs).imp
    fun _ hy hy' => cubic_noncharacteristic hc (ha _ hy) (hn _ hy) hy'⟩

end Heat.Helmholtz.Null
