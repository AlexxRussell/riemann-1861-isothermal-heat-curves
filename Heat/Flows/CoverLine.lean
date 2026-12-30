module

public import Heat.Flows.CoverSlice

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Cover

open Quadratic

def line (x y t : ℝ) : Point := ![x,y,t]

lemma line_update (x y t s : ℝ) : Function.update (line x y t) 2 s = line x y s := by
  funext i
  fin_cases i <;> simp [Function.update,line]

lemma line_analytic (x y t : ℝ) : AnalyticAt ℝ (line x y) t := by
  apply AnalyticAt.pi (f := fun i s => line x y s i)
  intro i
  fin_cases i
  · exact analyticAt_const
  · exact analyticAt_const
  · exact analyticAt_id

lemma line_deriv (x y t : ℝ) (v : Scalar) :
    coordinate 2 v (line x y t) = deriv (v ∘ line x y) t := by
  simp only [coordinate,line_update,Function.comp_def]
  rfl

lemma line_second (x y t : ℝ) (v : Scalar) :
    coordinate 2 (coordinate 2 v) (line x y t) = deriv (deriv (v ∘ line x y)) t := by
  rw [line_deriv]
  exact congrArg (fun f : ℝ → ℝ => deriv f t) (funext fun s => line_deriv x y s v)

variable {x y t : ℝ} {I : Set ℝ} {u : ℝ → Scalar}

lemma line_mem (h : x^2+y^2 < 1) (ht : t ∈ J) : line x y t ∈ domain := by
  refine ⟨by norm_num,?_⟩
  have h₁ : -(21/5) < t-π := by linarith [ht.1,pi_lt_d2]
  have h₂ : t-π < 21/5 := by linarith [ht.2,pi_lt_d2]
  simp only [Set.mem_ofPred_eq,line,center,Matrix.cons_val,sub_zero]
  nlinarith

lemma line_match {s : ℝ} (he : angle s = angle t + 2*π) :
    pair a b (line x y s) = pair a b (line x y t) := by
  simp [pair,a,b,p,z,line,Separation.a,he]

lemma domain_open : IsOpen domain := open_ball _ _

theorem on_line (h : x^2+y^2 < 1)
    (hi : IsOpen I) (hu : CaloricOn domain I u)
    (hb : ∀ s ∈ I, basicOnFibres a b domain (u s))
    (ha : ∀ s ∈ I, AnalyticOnNhd ℝ (u s) domain) :
    ∀ s ∈ I, ∀ t ∈ J, u s (line x y t) = u s (line x y 0) := by
  obtain ⟨σ,hs,_,he⟩ := overlap
  apply Mirror.rigidity (u := fun s => u s ∘ line x y) (J := J)
    isOpen_Ioo isPreconnected_Ioo hi hs
  · intro s hst r hr
    exact (ha s hst _ (line_mem h hr)).comp (line_analytic x y r)
  · intro s hst r hr
    have hx := line_mem h hr
    obtain ⟨F,hF⟩ := slice_exists domain_open hi hu hb hst
    rw [←line_second,←hF.vertical domain_open hx]
    exact (hu s hst _ hx).2
  have hm : ∀ᶠ r in 𝓝 0, σ r ∈ J :=
    hs.smooth.self_of_nhds.continuousAt (isOpen_Ioo.mem_nhds (by rw [hs.value]; exact target))
  filter_upwards [he,hm,isOpen_Ioo.mem_nhds source] with r hr hm' hr' s hst
  exact hb s hst _ (line_mem h hm') _ (line_mem h hr') (line_match hr)


/-- If the pure horizontal second derivative vanishes, restriction
to a short horizontal segment is affine. -/
lemma affine_near {F : Labels → ℝ} {r s : ℝ}
    (h : ∀ᶠ t in 𝓝 r, ContDiffAt ℝ 2 F ![t,s] ∧ normal F ![t,s] 0 = 0) :
    ∃ d c : ℝ, ∀ᶠ t in 𝓝 r, F ![t,s] = d*t + c := by
  obtain ⟨ε,hε,he⟩ := Metric.eventually_nhds_iff_ball.mp h
  let D := Metric.ball r ε
  have hm : r ∈ D := Metric.mem_ball_self hε
  have ho : IsOpen D := Metric.isOpen_ball
  have hc : IsPreconnected D := (convex_ball _ _).isPreconnected
  let d := fderiv ℝ F ![r,s] e₁
  have hf (t) (ht : t ∈ D) :
      HasDerivAt (fun w => fderiv ℝ F ![w,s] e₁) 0 t :=
    (first_dir (he t ht).1 e₁).congr_deriv (he t ht).2
  have hg (t) (ht : t ∈ D) : HasDerivAt (fun w => F ![w,s] - d*w) 0 t := by
    have hv : HasDerivAt (fun w => ![w,s] : ℝ → Labels) e₁ t := by
      rw [hasDerivAt_pi]
      intro i
      fin_cases i
      · exact hasDerivAt_id' _
      · exact hasDerivAt_const _ _
    have ha := ((he t ht).1.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt t hv
    have hk : HasDerivAt (fun w => d*w) d t := by compute_derivative
    exact (ha.sub hk).congr_deriv (sub_eq_zero.mpr (constant_on_interval ho hc hf t ht r hm))
  refine ⟨d,F ![r,s] - d*r,?_⟩
  filter_upwards [ho.mem_nhds hm] with t ht
  linarith only [constant_on_interval ho hc hg t ht r hm]

lemma at_zero : (0 : Point) ∈ domain := by
  have h := line_mem (x := 0) (y := 0) (by norm_num) source
  rwa [show line 0 0 0 = 0 by funext i; fin_cases i <;> rfl] at h

theorem horizontal_affine {F : Labels → ℝ} {v : Scalar} (h : Slice domain v F) :
    ∃ d c : ℝ, ∀ᶠ t in 𝓝 (1:ℝ), F ![t,0] = d*t+c := by
  have ho := labels_open domain_open (fun _ _ => Separation.mode_a.1.contDiffAt)
    (fun _ _ => harmonic_z.1.contDiffAt) (fun w _ => base_regular w)
  have hm : (![1,0] : Labels) ∈ pair p z '' domain :=
    ⟨0,at_zero,by simp [pair,p,Separation.a,z]⟩
  have hc : Continuous (fun w : ℝ => (![w,0] : Labels)) := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_id
    · exact continuous_const
  apply affine_near
  filter_upwards [hc.continuousAt (ho.mem_nhds hm)] with w hw
  exact ⟨h.smooth _ hw,h.horizontal domain_open hw⟩

end Cover
end Heat.Flows
