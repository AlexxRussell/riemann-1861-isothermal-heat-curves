module

public import Heat.Flows.ChangingTime
public import Heat.Flows.FieldDimension

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Changing
open Bivariate
open scoped ContDiff


variable {B U : Set Point} {I : Set ℝ} {f g a : Scalar} {μ k t : ℝ} {u : ℝ → Scalar}
    {p : Point} {q : Labels} {F G : Labels → ℝ}

open Snapshot Quadratic

lemma dimension (h : Data B f g μ) (hn : μ ≠ 0) (hc : IsPreconnected B)
    (hne : B.Nonempty) (hi : IsOpen I) (hj : IsPreconnected I) (ht : I.Nonempty) :
    Dimension B I (fun u => ClassicalOn B I u ∧ (∀ t ∈ I, basicOnArcs f g B (u t))) 4 ∧
    Dimension B I (fun u => ClassicalOn B I u ∧ (∀ t ∈ I, basicOnFibres f g B (u t))) 4 := by
  have ha (v w : Params) (t : ℝ) (x : Point) :
      realize f g μ (v+w) t x = realize f g μ v t x + realize f g μ w t x := by
    simp only [realize,solution_eq,Pi.add_apply]
    ring
  have hd (c : ℝ) (v : Params) (t : ℝ) (x : Point) :
      realize f g μ (c • v) t x = c * realize f g μ v t x := by
    simp only [realize,solution_eq,Pi.smul_apply,smul_eq_mul]
    ring
  have he (v w : Params) (hw : Agrees B I (realize f g μ v) (realize f g μ w)) : v = w :=
    unique h hne ht (v := v) (fun _ _ _ _ => rfl) hw
  exact ⟨dimension_of_solution (F := realize f g μ) ha hd
    (fun _ => classification h hn hc hne hi hj ht) he,
    dimension_of_solution (F := realize f g μ) ha hd
      (fun _ => whole_classification h hn hc hne hi hj ht) he⟩

lemma form_gradient (r s a b : ℝ) (z : Labels) :
    fderiv ℝ (form r s a b) z e₁ = s + z 1 * (-a * sin (z 0) + b * cos (z 0)) ∧
    fderiv ℝ (form r s a b) z e₂ = a * cos (z 0) + b * sin (z 0) := by
  have hf := form_analytic r s a b z
  have h₁ : X (Bivariate.atPoint hf) =
      Bivariate.scalar z s + label z 1 * (-Bivariate.scalar z a * S z + Bivariate.scalar z b * C z) := by
    rw [form_at]
    simp [modes]
  have h₂ : Y (Bivariate.atPoint hf) = Bivariate.scalar z a*C z + Bivariate.scalar z b*S z := by
    rw [form_at]
    simp [modes]
  have he₁ : step e₁ (form r s a b) =ᶠ[𝓝 z] (fun y =>
      s + y 1 * (-a * sin (y 0) + b * cos (y 0))) := Germ.coe_eq.mp (congrArg Subtype.val h₁)
  have he₂ : step e₂ (form r s a b) =ᶠ[𝓝 z] (fun y =>
      a*cos (y 0) + b*sin (y 0)) := Germ.coe_eq.mp (congrArg Subtype.val h₂)
  exact ⟨he₁.self_of_nhds,he₂.self_of_nhds⟩

lemma solution_gradient (h : Data B f g μ) (hp : p ∈ B) (r s a b t : ℝ) :
    gradient (solution f g μ r s a b t) p =
      (s+exp (μ*t) * (g p * (-a * sin (f p)+b * cos (f p)))) • gradient f p +
      (exp (μ*t) * (a*cos (f p)+b*sin (f p))) • gradient g p := by
  have he := form_gradient r s (exp (μ*t)*a) (exp (μ*t)*b) (pair f g p)
  rw [solution,slice,grad_chain (h.first _ hp).differentiableAt
    (h.second _ hp).differentiableAt (form_analytic _ _ _ _ _).differentiableAt,he.1,he.2]
  simp only [pair,Matrix.cons_val]
  congr 2 <;> ring


theorem spans_iff (h : Data B f g μ) (hn : μ ≠ 0) (hi : IsOpen I) (ht : I.Nonempty)
    (hp : p ∈ B) (r s a b : ℝ) :
    Spanning (solution f g μ r s a b) I p ↔ s ≠ 0 ∧ a*cos (f p)+b*sin (f p) ≠ 0 := by
  have hh : Chart B f g :=
    ⟨h.dom,fun _ hx => (h.first _ hx).contDiffAt,fun _ hx => (h.second _ hx).contDiffAt,h.reg⟩
  have hs := solution_classical h hi r s a b
  have hb : ∀ t ∈ I, basicOnArcs f g B (solution f g μ r s a b t) :=
    arcs_of_whole (agrees_whole (fun _ _ _ _ => rfl))
  rw [hh.spanning_iff hp (fun t ht x hx => (hs.heat t ht x hx).1) hb]
  have hp' (v w : ℝ) :
      regular (solution f g μ r s a b v) (solution f g μ r s a b w) p ↔
        s ≠ 0 ∧ a*cos (f p)+b*sin (f p) ≠ 0 ∧ w ≠ v := by
    rw [regular_transform (solution_gradient h hp r s a b v) (solution_gradient h hp r s a b w),
      and_iff_left (h.reg _ hp)]
    let A := g p * (-a * sin (f p)+b * cos (f p))
    let D := a*cos (f p)+b*sin (f p)
    rw [show (s+exp (μ*v)*A)*(exp (μ*w)*D) - exp (μ*v)*D*(s+exp (μ*w)*A) =
      s * (D * (exp (μ*w)-exp (μ*v))) by ring]
    simp only [ne_eq,mul_eq_zero,not_or,sub_eq_zero,exp_eq_exp,mul_right_inj' hn,D]
  constructor
  · rintro ⟨v,_,w,_,hr⟩
    exact ⟨((hp' v w).mp hr).1,((hp' v w).mp hr).2.1⟩
  rintro ⟨hs',hd⟩
  obtain ⟨v,hv⟩ := ht
  obtain ⟨w,hw,hw'⟩ := inside_open hi hv
  exact ⟨v,hv,w,hw,(hp' v w).mpr ⟨hs',hd,hw'.ne'⟩⟩

end Changing
end Heat.Flows
