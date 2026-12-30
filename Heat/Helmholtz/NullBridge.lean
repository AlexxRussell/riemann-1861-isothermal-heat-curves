module

public import Heat.Helmholtz.NullNormal

@[expose] public section

/-! The analytic Helmholtz and fibre derivatives in spatial germs. -/

noncomputable section
namespace Heat.Helmholtz.Null
open Flows Real Matrix Set Filter
open scoped Topology ContDiff Matrix


variable {o : Point} {B : Set Point} {a b c f : Scalar} {μ ν ρ : ℝ}

lemma D_axis (h : AnalyticAt ℝ a o) (i : Fin 3) :
    D (axis i) a o = gradient a o i := by rw [D_grad _ h,dot_axis]

lemma D_axis₂ (h : AnalyticAt ℝ a o) (i : Fin 3) :
    D (axis i) (D (axis i) a) o = D (axis i) (gradient a) o i := by
  have he : D (axis i) a =ᶠ[𝓝 o] fun x => gradient a x i :=
    h.eventually_analyticAt.mono fun _ hz => D_axis hz _
  rw [D_congr _ he,D_coord _ (anaGrad h)]

lemma lap_germ (h : AnalyticAt ℝ a o) (he : ∀ᶠ z in 𝓝 o, laplacian a z = μ*a z) :
    lap (germ h) = C o μ * germ h := by
  simp only [lap,X,Y,Z,dir_germ,germ_add,germ_scale,germ_eq]
  filter_upwards [h.eventually_analyticAt,he] with z hz he
  simpa only [Pi.add_apply,Pi.mul_apply,D_axis₂ hz] using (lap_trace hz).symm.trans he

lemma triple_germ (ho : IsOpen B) (hx : o ∈ B) (h : Triple B a b c μ ν ρ)
    (ha : AnalyticAt ℝ a o) (hb : AnalyticAt ℝ b o) (hc : AnalyticAt ℝ c o) :
    Wave (germ ha) (germ hb) (germ hc) μ ν ρ :=
  ⟨lap_germ ha ((ho.eventually_mem hx).mono h.first.2),
    lap_germ hb ((ho.eventually_mem hx).mono h.second.2),
    lap_germ hc ((ho.eventually_mem hx).mono h.third.2),h.distinct⟩

lemma dot_germ (ha : AnalyticAt ℝ a o) (hb : AnalyticAt ℝ b o) :
    G (germ ha) (germ hb) = germ (anaDot (anaGrad ha) (anaGrad hb)) := by
  simp only [G,X,Y,Z,dir_germ,germ_add,germ_mul,germ_eq]
  filter_upwards [ha.eventually_analyticAt,hb.eventually_analyticAt] with z h₁ h₂
  simp only [Pi.add_apply,Pi.mul_apply,D_axis h₁,D_axis h₂,dot₃]

lemma tangent_germ (ha : AnalyticAt ℝ a o) (hb : AnalyticAt ℝ b o) (hf : AnalyticAt ℝ f o) :
    T (germ ha) (germ hb) (germ hf) = germ (anaZ ha hb hf) := by
  simp only [T,Jac,X,Y,Z,dir_germ,germ_add,germ_sub,germ_mul,germ_eq]
  filter_upwards [ha.eventually_analyticAt,hb.eventually_analyticAt,hf.eventually_analyticAt]
    with z h₁ h₂ h₃
  simp only [Pi.add_apply,Pi.mul_apply,Pi.sub_apply,D_axis h₁,D_axis h₂,D_axis h₃,
    Z_scalar _ _ h₃.differentiableAt,tangent,cross_apply,dot₃,Matrix.cons_val]
  ring

lemma T_coord {A : Point → Point} (ha : AnalyticAt ℝ a o) (hb : AnalyticAt ℝ b o)
    (h : AnalyticAt ℝ A o) (i : Fin 3) :
    T (germ ha) (germ hb) (germ (anaCoord h i)) = germ (anaCoord (anaZ ha hb h) i) := by
  rw [tangent_germ,germ_eq]
  exact h.eventually_analyticAt.mono fun _ hz => Z_coord a b hz i

lemma G_gram (ha : AnalyticAt ℝ a o) (hb : AnalyticAt ℝ b o) :
    G (germ ha) (germ ha) = germ (anaCoord (anaGram ha hb) 0) ∧
    G (germ ha) (germ hb) = germ (anaCoord (anaGram ha hb) 1) ∧
    G (germ hb) (germ hb) = germ (anaCoord (anaGram ha hb) 2) := by
  simp only [dot_germ]
  exact ⟨rfl,rfl,rfl⟩

lemma wedge_germ (ha : AnalyticAt ℝ a o) (hb : AnalyticAt ℝ b o)
    (ht : ¬ Three (germ ha) (germ hb)) : wedge a b =ᶠ[𝓝 o] fun _ => 0 := by
  unfold Three at ht
  obtain ⟨h₁,h₂,h₃⟩ := G_gram ha hb
  have h := not_not.mp ht
  simp only [Parallel,h₁,h₂,h₃,T_coord ha hb (anaGram ha hb),
    T_coord ha hb (anaZ ha hb (anaGram ha hb)),germ_mul,germ_eq] at h
  filter_upwards [h.1,h.2.1,h.2.2] with x hx hy hz
  change first a b x 1 * second a b x 2 = first a b x 2 * second a b x 1 at hx
  change first a b x 2 * second a b x 0 = first a b x 0 * second a b x 2 at hy
  change first a b x 0 * second a b x 1 = first a b x 1 * second a b x 0 at hz
  ext i
  fin_cases i <;> simp [wedge,cross_apply,hx,hy,hz]

theorem rank_germ (ho : IsOpen B) (hc : IsPreconnected B) (hx : o ∈ B)
    (h : Triple B a b c μ ν ρ) (hr : RankCase B a b c 3)
    (ha : AnalyticAt ℝ a o) (hb : AnalyticAt ℝ b o) : Three (germ ha) (germ hb) := by
  by_contra hs
  have he : AnalyticOnNhd ℝ (wedge a b) B := fun x h₀ =>
    anaWedge (Reg.eigen_analytic ho h.first _ h₀) (Reg.eigen_analytic ho h.second _ h₀)
  have hz := he.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hc hx (wedge_germ ha hb hs)
  obtain ⟨z,hz',hne⟩ := (rank_tests h ho hc hr.1.2.2 hr.2.1.1).2.2.mp hr.2.2
  exact hne (hz hz')

end Heat.Helmholtz.Null
