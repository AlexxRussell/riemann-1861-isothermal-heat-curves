module

public import Heat.Helmholtz.Functional

@[expose] public section

/-! A compactly supported function is analytic off the support of
its Laplacian. Localization removes the support hypothesis. -/

noncomputable section
namespace Heat.Helmholtz.Reg
open Flows Real Matrix Set Filter MeasureTheory
open scoped Topology ContDiff


variable {f : Field} {x : E}

lemma recover (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f)
    (hx : x ∉ tsupport (lap f)) [CompactSpace (tsupport (lap f))] :
    integralKernel (restrictMap (tsupport (lap f)) (lap_continuous hf)) (x,0) =
      -8 * (f x * mass) := by
  let K := tsupport (lap f)
  let g := restrictMap K (lap_continuous hf)
  have hcont := (integral_analytic g hx).continuousAt
  have ht : ContinuousAt (fun ε => integralKernel g (x,ε)) 0 :=
    hcont.comp (f := fun ε => (x,ε)) (by fun_prop)
  have hlim : Tendsto (fun ε => ∫ y, lap f y * kernel x ε y) (𝓝[>] 0)
      (𝓝 (integralKernel g (x,0))) := by
    refine (ht.continuousWithinAt (s := Ioi 0)).tendsto.congr' (Eventually.of_forall ?_)
    intro ε
    exact integral_formula (lap_continuous hf) (Set.Subset.refl _) hx ε
  exact tendsto_nhds_unique hlim (green_limit hf hc x)

theorem analytic_of_compact (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f)
    (hx : x ∉ tsupport (lap f)) : AnalyticAt ℝ f x := by
  let K := tsupport (lap f)
  have hK : IsCompact K := lap_compact hc
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let g := restrictMap K (lap_continuous hf)
  have h₁ : AnalyticAt ℝ (fun y => integralKernel g (y,0)) x :=
    (integral_analytic g hx).comp₂ analyticAt_id analyticAt_const
  have h₂ : AnalyticAt ℝ (fun y => (-8*mass)⁻¹ * integralKernel g (y,0)) x :=
    analyticAt_const.mul h₁
  apply h₂.congr
  filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hx] with y hy
  have he : integralKernel g (y,0) = -8 * (f y * mass) := recover hf hc hy
  rw [he,show -8*(f y*mass) = (-8*mass)*f y by ring,
    inv_mul_cancel_left₀ (mul_ne_zero (by norm_num) mass_pos.ne')]

theorem harmonic_analytic (hf : ContDiffAt ℝ 2 f x)
    (h : ∀ᶠ y in 𝓝 x, lap f y = 0) : AnalyticAt ℝ f x := by
  obtain ⟨F,hF,hc,he⟩ := localize hf
  exact (analytic_of_compact hF hc (away_lap h he)).congr he

end Heat.Helmholtz.Reg
