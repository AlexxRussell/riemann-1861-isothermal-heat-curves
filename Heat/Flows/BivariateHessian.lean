module

public import Heat.Flows.BivariateODE

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Bivariate
open scoped ContDiff


variable {p : Labels} {F G : Labels → ℝ}

/-- Vanishing Hessian as a statement in the ring of analytic germs. -/
theorem plane (f : germs p) (hxx : X (X f) = 0) (hxy : X (Y f) = 0) (hyy : Y (Y f) = 0) :
    ∃ a b d : ℝ, f = scalar p a * label p 0 + scalar p b * label p 1 + scalar p d := by
  obtain ⟨a,ha⟩ := constant (X f) hxx (by rw [yx,hxy])
  obtain ⟨b,hb⟩ := constant (Y f) hxy hyy
  obtain ⟨d,hd⟩ := constant (f - (scalar p a * label p 0 + scalar p b * label p 1))
    (by simp [show diff e₁ f = _ from ha]) (by simp [show diff e₂ f = _ from hb])
  exact ⟨a,b,d,(sub_eq_iff_eq_add'.mp hd)⟩

def determinant (f : germs p) : germs p := X (X f) * Y (Y f) - X (Y f) ^ 2

/-- A Hessian field proportional to a nonsingular Hessian has constant
proportionality factor. Both mixed derivative identities are essential. -/
theorem rigidity (f g w : germs p)
    (hd : ∀ z : germs p, determinant f * z = 0 → z = 0)
    (hxx : X (X g) = w * X (X f)) (hxy : X (Y g) = w * X (Y f))
    (hyy : Y (Y g) = w * Y (Y f)) :
    ∃ a b d t : ℝ, g = scalar p a * label p 0 + scalar p b * label p 1 +
      scalar p d + scalar p t * f := by
  have h₁ : Y w * X (X f) = X w * X (Y f) := by
    have he := congrArg Y hxx
    rw [yx,yx g,hxy] at he
    simp only [Y,X,diff_mul] at he
    have h₀ : diff e₂ (X (X f)) = X (X (Y f)) := by change Y (X (X f)) = _; rw [yx,yx f]
    rw [h₀] at he
    exact (add_right_cancel he).symm
  have h₂ : Y w * X (Y f) = X w * Y (Y f) := by
    have he := congrArg Y hxy
    rw [yx,hyy] at he
    simp only [Y,X,diff_mul] at he
    rw [comm e₂ e₁ (Y f)] at he
    exact (add_right_cancel he).symm
  obtain ⟨t,ht⟩ := constant w (hd _ (by
      unfold determinant
      linear_combination X (Y f) * h₁ - X (X f) * h₂))
    (hd _ (by
      unfold determinant
      linear_combination Y (Y f) * h₁ - X (Y f) * h₂))
  subst w
  obtain ⟨a,b,d,he⟩ := plane (g - scalar p t * f)
    (by simp only [X,diff_sub,diff_mul,diff_scalar,zero_mul,zero_add]; exact sub_eq_zero.mpr hxx)
    (by simp only [X,Y,diff_sub,diff_mul,diff_scalar,zero_mul,zero_add]; exact sub_eq_zero.mpr hxy)
    (by simp only [Y,diff_sub,diff_mul,diff_scalar,zero_mul,zero_add]; exact sub_eq_zero.mpr hyy)
  exact ⟨a,b,d,t,sub_eq_iff_eq_add.mp he⟩


/-- Four times the determinant of the symmetric bilinear form, using
the sum of the two off-diagonal entries as the middle coordinate. -/
def discriminant (n : Point) : ℝ := 4 * n 0 * n 2 - n 1 ^ 2

lemma discriminant_smul (t : ℝ) (n : Point) :
    discriminant (t • n) = t ^ 2 * discriminant n := by
  simp only [discriminant,Pi.smul_apply,smul_eq_mul]
  ring

lemma normal_steps (hf : AnalyticAt ℝ F p) : normal F p =
    ![step e₁ (step e₁ F) p,2*step e₁ (step e₂ F) p,step e₂ (step e₂ F) p] := by
  have he : Hess F p e₁ e₂ = Hess F p e₂ e₁ :=
    (hf.contDiffAt (n := 2) |>.isSymmSndFDerivAt (by simp)).eq _ _
  simp only [normal,step_second _ _ hf,he,two_mul]

lemma normal_coord (hf : AnalyticAt ℝ F p) (i : Fin 3) :
    AnalyticAt ℝ (fun z => normal F z i) p := by
  have h₁ := step_analytic (step_analytic hf e₁) e₁
  have h₂ := (analyticAt_const (v := (2:ℝ))).mul (step_analytic (step_analytic hf e₂) e₁)
  have h₃ := step_analytic (step_analytic hf e₂) e₂
  fin_cases i
  · apply h₁.congr
    filter_upwards [hf.eventually_analyticAt] with y hy
    rw [normal_steps hy];rfl
  · apply h₂.congr
    filter_upwards [hf.eventually_analyticAt] with y hy
    rw [normal_steps hy];rfl
  · apply h₃.congr
    filter_upwards [hf.eventually_analyticAt] with y hy
    rw [normal_steps hy];rfl

lemma determinant_regular (hf : AnalyticAt ℝ F p) (h : discriminant (normal F p) ≠ 0)
    (z : germs p) (he : determinant (atPoint hf)*z = 0) : z = 0 := by
  obtain ⟨Z,hz,rfl⟩ := rep z
  let D := fun y => step e₁ (step e₁ F) y * step e₂ (step e₂ F) y - step e₁ (step e₂ F) y ^ 2
  have hd : AnalyticAt ℝ D p := ((step_analytic (step_analytic hf e₁) e₁).mul
    (step_analytic (step_analytic hf e₂) e₂)).sub ((step_analytic (step_analytic hf e₂) e₁).pow 2)
  have hn : D p ≠ 0 := by
    intro hh
    apply h
    rw [normal_steps hf]
    simp only [discriminant,Matrix.cons_val]
    unfold D at hh
    linear_combination 4 * hh
  have hw : (fun y => D y * Z y) =ᶠ[𝓝 p] fun _ => (0:ℝ) :=
    Germ.coe_eq.mp (congrArg Subtype.val he)
  apply (zero_iff hz).mpr
  filter_upwards [hd.continuousAt.eventually_ne hn,hw] with y hy he
  exact (mul_eq_zero.mp he).resolve_left hy

theorem flat (hf : AnalyticAt ℝ F p) (hn : ∀ᶠ y in 𝓝 p, normal F y = 0) :
    ∃ a b d : ℝ, F =ᶠ[𝓝 p] fun z => a*z 0 + b*z 1 + d := by
  have hh (v w : Labels) : diff v (diff w (atPoint hf)) = 0 := by
    rw [value,value,zero_iff]
    filter_upwards [hf.eventually_analyticAt,hn] with y hy he
    rw [step_second v w hy,(hess_zero_iff hy.contDiffAt).mp he]
    rfl
  obtain ⟨a,b,d,hd⟩ := plane (atPoint hf) (hh _ _) (hh _ _) (hh _ _)
  exact ⟨a,b,d,Germ.coe_eq.mp (congrArg Subtype.val hd)⟩


theorem span (hf : AnalyticAt ℝ F p) (hg : AnalyticAt ℝ G p)
    (hd : discriminant (normal F p) ≠ 0)
    (h : ∀ᶠ z in 𝓝 p, ∃ t : ℝ, normal G z = t • normal F z) :
    ∃ a b d t : ℝ, G =ᶠ[𝓝 p] fun z => a*z 0 + b*z 1 + d + t*F z := by
  obtain ⟨i,hi⟩ : ∃ i, normal F p i ≠ 0 := by
    by_contra! hn
    exact hd (by simp [discriminant,hn])
  let W := fun z => normal G z i / normal F z i
  have hw : AnalyticAt ℝ W p := (normal_coord hg i).div (normal_coord hf i) hi
  have hh : ∀ᶠ z in 𝓝 p, normal G z = W z • normal F z := by
    filter_upwards [h,(normal_coord hf i).continuousAt.eventually_ne hi] with z hz hn
    obtain ⟨t,ht⟩ := hz
    have he : W z = t := by
      simp only [W,ht,Pi.smul_apply,smul_eq_mul]
      exact mul_div_cancel_right₀ _ hn
    rw [he,ht]
  have he : ∀ᶠ z in 𝓝 p, step e₁ (step e₁ G) z = W z * step e₁ (step e₁ F) z ∧
      step e₁ (step e₂ G) z = W z * step e₁ (step e₂ F) z ∧
      step e₂ (step e₂ G) z = W z * step e₂ (step e₂ F) z := by
    filter_upwards [hh,hf.eventually_analyticAt,hg.eventually_analyticAt] with z hz h₁ h₂
    rw [normal_steps h₁,normal_steps h₂] at hz
    have he : 2 * step e₁ (step e₂ G) z = W z * (2 * step e₁ (step e₂ F) z) := congrFun hz 1
    exact ⟨congrFun hz 0,by linarith,congrFun hz 2⟩
  have hxx : X (X (atPoint hg)) = atPoint hw * X (X (atPoint hf)) := by
    apply Subtype.ext
    exact (show step e₁ (step e₁ G) =ᶠ[𝓝 p] fun z => W z * step e₁ (step e₁ F) z
      from he.mono fun _ hz => hz.1).germ_eq
  have hxy : X (Y (atPoint hg)) = atPoint hw * X (Y (atPoint hf)) := by
    apply Subtype.ext
    exact (show step e₁ (step e₂ G) =ᶠ[𝓝 p] fun z => W z * step e₁ (step e₂ F) z
      from he.mono fun _ hz => hz.2.1).germ_eq
  have hyy : Y (Y (atPoint hg)) = atPoint hw * Y (Y (atPoint hf)) := by
    apply Subtype.ext
    exact (show step e₂ (step e₂ G) =ᶠ[𝓝 p] fun z => W z * step e₂ (step e₂ F) z
      from he.mono fun _ hz => hz.2.2).germ_eq
  obtain ⟨a,b,d,t,ht⟩ := rigidity _ _ _ (determinant_regular hf hd) hxx hxy hyy
  exact ⟨a,b,d,t,Germ.coe_eq.mp (congrArg Subtype.val ht)⟩

end Bivariate
end Heat.Flows
