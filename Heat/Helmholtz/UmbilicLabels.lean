module

public import Heat.Helmholtz.UmbilicWedge

@[expose] public section

/-! Ordering the labels by the nonzero pure Hessian entry. -/

noncomputable section
namespace Heat.Helmholtz.Umbilic
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line (pack grad_at grad_sub cross_pack dot_pack evaluate evaluate_at)
open Conic (RegularGerm inverse_of_value parallel_grad parallel_pair)


open Bivariate (step step_analytic step_second)
variable {a b : Scalar} {p : Point} {F : Labels → ℝ} {v w : Labels} {A B m ρ t : germs p}

lemma inverse_relation (h : Line.grad m = t • (Line.grad A + ρ • Line.grad B))
    (ht : evaluate p t ≠ 0) :
    ∃ r : germs p, r ≠ 0 ∧ Line.grad A = r • Line.grad m - ρ • Line.grad B := by
  obtain ⟨r,hr⟩ := inverse_of_value ht
  refine ⟨r,fun he => by simp [he] at hr,?_⟩
  rw [h,smul_smul,hr,one_smul,add_sub_cancel_right]

lemma label_relation (h : Symbol.Moving F v w (pair a b p))
    (ha : AnalyticAt ℝ a p) (hb : AnalyticAt ℝ b p)
    (hf : AnalyticAt ℝ F (pair a b p))
    (ho : (v = e₁ ∧ w = e₂ ∧ A = Null.atPoint ha ∧ B = Null.atPoint hb) ∨
      (v = e₂ ∧ w = e₁ ∧ A = Null.atPoint hb ∧ B = Null.atPoint ha)) :
    let hp := Null.ana_pair ha hb
    let m := Null.atPoint ((step_analytic hf v).comp hp)
    let ρ := Null.atPoint ((h.analytic hf).comp hp)
    ∃ r : germs p, r ≠ 0 ∧ Line.grad A = r • Line.grad m - ρ • Line.grad B := by
  dsimp only
  have hp := Null.ana_pair ha hb
  have hv := (step_analytic (step_analytic hf v) v).comp hp
  refine inverse_relation (t := Null.atPoint hv) ?_ h.nonzero
  have hd (i) : ∀ᶠ z in 𝓝 p,
      D (axis i) (step v F ∘ pair a b) z =
        step e₁ (step v F) (pair a b z) * D (axis i) a z +
          step e₂ (step v F) (pair a b z) * D (axis i) b z := by
    filter_upwards [ha.eventually_analyticAt,hb.eventually_analyticAt,
      hp.continuousAt.eventually hf.eventually_analyticAt] with z ha hb hf
    exact Symbol.d_pair ha hb (step_analytic hf v) _
  have he : ∀ᶠ z in 𝓝 p, step w (step v F) (pair a b z) =
      Symbol.direction F v w (pair a b z) * step v (step v F) (pair a b z) := by
    filter_upwards [hp.continuousAt.eventually (h.depends hf),
      hp.continuousAt.eventually hf.eventually_analyticAt] with z hz hf
    rw [step_second _ _ hf,(hf.contDiffAt (n := 2) |>.isSymmSndFDerivAt (by simp)).eq w v,
      ←step_second _ _ hf]
    rcases h.order with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact hz.1
    exact hz.2
  funext i
  rcases ho with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
  · apply (eq_iff (anaD ((step_analytic hf e₁).comp hp) (axis i))
      (hv.mul ((anaD ha (axis i)).add (((h.analytic hf).comp hp).mul (anaD hb (axis i)))))).mpr
    filter_upwards [hd i,he] with z hz he
    simp only [Pi.mul_apply,Pi.add_apply,Function.comp_apply,hz,he]
    ring
  apply (eq_iff (anaD ((step_analytic hf e₂).comp hp) (axis i))
    (hv.mul ((anaD hb (axis i)).add (((h.analytic hf).comp hp).mul (anaD ha (axis i)))))).mpr
  filter_upwards [hd i,he] with z hz he
  simp only [Pi.mul_apply,Pi.add_apply,Function.comp_apply,hz,he]
  ring

end Heat.Helmholtz.Umbilic
