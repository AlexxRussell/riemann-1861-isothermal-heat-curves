module

public import Heat.Helmholtz.Partition

@[expose] public section

/-! A planar rank-one factorization can be lifted to a three-dimensional
submersion by adjoining the last coordinate. -/

noncomputable section
namespace Heat.Helmholtz.Fiber
open Flows Real Matrix Set Filter
open scoped Topology ContDiff

namespace Envelope

variable {p : Labels} {x : Point} {T F : Labels → ℝ}


def xy : Point →L[ℝ] Labels :=
  ContinuousLinearMap.pi (fun i => ContinuousLinearMap.proj i.castSucc)

def z : Point →L[ℝ] ℝ := ContinuousLinearMap.proj 2

@[simp] lemma xy_join (q : Labels) (r : ℝ) : xy (Flows.join q r) = q := by
  funext i
  fin_cases i <;> rfl

@[simp] lemma z_join (q : Labels) (r : ℝ) : z (Flows.join q r) = r := rfl

lemma embedded (r : ℝ) : AnalyticAt ℝ (fun q => Flows.join q r) p := by
  apply ContDiffAt.analyticAt
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i
  · exact (contDiff_apply ℝ (fun _ : Fin 2 => ℝ) 0).contDiffAt
  · exact (contDiff_apply ℝ (fun _ : Fin 2 => ℝ) 1).contDiffAt
  exact contDiffAt_const

lemma grade (h : AnalyticAt ℝ F (xy x)) :
    gradient (F ∘ xy) x = ![fderiv ℝ F (xy x) e₁,fderiv ℝ F (xy x) e₂,0] := by
  have hh := h.differentiableAt.hasFDerivAt.comp x xy.hasFDerivAt
  have hd (i : Fin 3) : gradient (F ∘ xy) x i = fderiv ℝ F (xy x) (xy (Pi.single i 1)) := by
    have h' := (partial_at hh.differentiableAt i).deriv
    rw [hh.fderiv] at h'
    exact h'
  have h₀ : xy (Pi.single 0 1) = e₁ := by
    funext i
    fin_cases i <;> simp [xy,e₁]
  have h₁ : xy (Pi.single 1 1) = e₂ := by
    funext i
    fin_cases i <;> simp [xy,e₂]
  have h₂ : xy (Pi.single 2 1) = 0 := by
    funext i
    fin_cases i <;> simp [xy]
  funext i
  rw [hd]
  fin_cases i <;> simp [h₀,h₁,h₂]

lemma grade_z (x : Point) : gradient z x = ![0,0,1] := by
  have hd (i : Fin 3) : gradient z x i = z (Pi.single i 1) := by
    have hh := (partial_at (p:=x) z.differentiableAt i).deriv
    rw [z.hasFDerivAt.fderiv] at hh
    exact hh
  funext i
  rw [hd]
  fin_cases i <;> simp [z]

lemma submersion (h : AnalyticAt ℝ T (xy x)) (hn : fderiv ℝ T (xy x) e₁ ≠ 0) :
    regular (T ∘ xy) z x := by
  rw [regular,grade h,grade_z]
  intro he
  have hz := congrFun he 1
  simp [cross_apply] at hz
  exact hn hz

lemma flat (h : AnalyticAt ℝ T (xy x)) (hf : AnalyticAt ℝ F (xy x))
    (he : fderiv ℝ F (xy x) e₁ * fderiv ℝ T (xy x) e₂ =
      fderiv ℝ F (xy x) e₂ * fderiv ℝ T (xy x) e₁) : Z (T ∘ xy) z (F ∘ xy) x = 0 := by
  rw [Z_scalar _ _ (hf.comp (xy.analyticAt x)).differentiableAt,tangent,grade hf,grade h,
    grade_z,dot₃]
  simp [cross_apply]
  linear_combination he

end Envelope

end Heat.Helmholtz.Fiber
