module

public import Heat.Flows.CoverMap

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Cover

lemma analytic_p (x : Point) : AnalyticAt ℝ p x := by
  have h (i : Fin 3) : AnalyticAt ℝ (fun y : Point => y i) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).analyticAt x
  exact (h 0).rexp.mul (Real.analyticAt_cos.comp (h 1))

lemma analytic (x : Point) : AnalyticAt ℝ a x ∧ AnalyticAt ℝ b x := by
  have hz : AnalyticAt ℝ z x := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2).analyticAt x
  have h : AnalyticAt ℝ (angle ∘ z) x :=
    hz.add (Real.analyticAt_sin.comp (hz.div_const (c := 2))).div_const
  exact ⟨(analytic_p x).rexp.mul (Real.analyticAt_cos.comp h),
    (analytic_p x).rexp.mul (Real.analyticAt_sin.comp h)⟩

def wave (k : ℝ) (x : Point) := sin (k * z x)

lemma dwave (k : ℝ) :
    Partials (wave k) (fun _ => 0) (fun _ => 0) (fun x => k * cos (k * z x)) := by
  unfold wave z
  constructor <;> funext x <;> apply coordinate_of_deriv <;>
    simp [Function.update] <;> compute_derivative

lemma mode_wave (k : ℝ) : Eigen (wave k) (-(k^2)) := by
  refine ⟨by unfold wave z; fun_prop,fun x => ?_⟩
  rw [(dwave k).lap]
  have h : coordinate 2 (fun x => k * cos (k * z x)) x = -(k^2)*wave k x := by
    apply coordinate_of_deriv
    simp [Function.update,z,wave]
    compute_derivative
  rw [h]
  simp [coordinate]

lemma gradient_wave (k : ℝ) (x : Point) :
    gradient (wave k) x = (k*cos (k*z x)) • gradient z x := by
  rw [(dwave k).grad,dz.grad]
  funext i
  fin_cases i <;> simp

lemma waves_span (x : Point) : planeRank p (wave 1) (wave 2) x := by
  have he : Submodule.span ℝ {gradient p x,gradient (wave 1) x,gradient (wave 2) x} =
      Submodule.span ℝ {gradient p x,gradient z x} := by
    rw [gradient_wave,gradient_wave]
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro y (rfl | rfl | hh)
      · exact Submodule.subset_span (by simp)
      · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
      · rw [Set.mem_singleton_iff.mp hh]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    rw [Submodule.span_le]
    rintro y (rfl | hh)
    · exact Submodule.subset_span (by simp)
    rw [Set.mem_singleton_iff.mp hh]
    by_cases h : cos (z x) = 0
    · have hn : 2 * cos (2 * z x) ≠ 0 := by rw [cos_two_mul,h]; norm_num
      exact (Submodule.smul_mem_iff _ hn).mp (Submodule.subset_span (by simp))
    · have hn : 1 * cos (1 * z x) ≠ 0 := by simpa using h
      exact (Submodule.smul_mem_iff _ hn).mp (Submodule.subset_span (by simp))
  unfold planeRank
  rw [he]
  exact rank_of_regular (base_regular x)


def witness (t : ℝ) (x : Point) :=
  p x + exp (-t) * sin (z x) + exp (-4*t) * sin (2*z x)

theorem arc_solution :
    Caloric witness ∧
    (∀ (B : Set Point) t, basicOnArcs a b B (witness t)) ∧
    ∀ I : Set ℝ, IsOpen I → I.Nonempty → ∀ x, Spanning witness I x := by
  have h := three_modes Separation.mode_a (mode_wave 1) (mode_wave 2) (by norm_num)
  have he : witness = fun t x => exp (0*t) * Separation.a x +
      exp (-(1^2)*t) * wave 1 x + exp (-(2^2)*t) * wave 2 x := by
    funext t x
    norm_num [witness,p,wave]
  refine ⟨he.symm ▸ h.1,?_,fun I ho hi x => ?_⟩
  · intro B t x hx y hy w hw
    rw [same_arc hx] at hy hw
    have h₁ := connectedComponentIn_subset _ _ hy
    have h₂ := connectedComponentIn_subset _ _ hw
    simp only [witness,h₁.2.1,h₁.2.2,h₂.2.1,h₂.2.2]
  · rw [he]
    exact (h.2 I ho hi x).mpr (waves_span _)

end Cover
end Heat.Flows
