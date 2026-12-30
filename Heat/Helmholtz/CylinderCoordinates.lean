module

public import Heat.Helmholtz.ConicPropagation
public import Heat.Helmholtz.EnvelopeGlobal

@[expose] public section

/-! Global coordinates for fixed rank-one Hessian direction. The reversed ordering covers critical points of the first shear. -/

noncomputable section
namespace Heat.Helmholtz.Cylinder
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Fiber.Envelope (shear shear_ana shear_grad Coefficient factor_scalar scalar_profile open_label)


variable {B : Set Point} {a b c : Scalar} {x : Point} {μ ν σ k d : ℝ}

lemma reverse (hc : Coefficient B a b c k d) : Coefficient B c b a (-d) (-k) := by
  intro y hy
  rw [neg_neg,tangent,← cross_anticomm]
  exact neg_eq_zero.mpr (hc y hy)

lemma regular_shear (ha : AnalyticAt ℝ a x) (hb : AnalyticAt ℝ b x) (k : ℝ) :
    regular (shear a b k) b x ↔ regular a b x := by
  simp only [regular,shear_grad ha hb,map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,
    cross_self,smul_zero,add_zero]

lemma shear_nonzero (ha : AnalyticAt ℝ a x) (hb : AnalyticAt ℝ b x) (hr : regular a b x)
    (k : ℝ) : gradient (shear a b k) x ≠ 0 := by
  have hh := (regular_shear ha hb k).mpr hr
  intro hz
  exact hh (by rw [hz,map_zero,LinearMap.zero_apply])

lemma dependent (ha : AnalyticAt ℝ a x) (hb : AnalyticAt ℝ b x) (hc : AnalyticAt ℝ c x)
    (hn : gradient (shear a b k) x ≠ 0)
    (he : tangent (shear a b k) (shear c b (-d)) x = 0) :
    ∃ t : ℝ, gradient c x = t • gradient a x + (d+k*t) • gradient b x := by
  obtain ⟨t,ht⟩ := Helmholtz.parallel he hn
  rw [shear_grad hc hb,shear_grad ha hb,neg_smul,← sub_eq_add_neg] at ht
  refine ⟨t,?_⟩
  rw [sub_eq_iff_eq_add.mp ht,smul_add,smul_smul,add_assoc,←add_smul,mul_comm t,add_comm _ d]

lemma covers (h : Triple B a b c μ ν σ) (ho : IsOpen B) (hx : x ∈ B)
    (he : Coefficient B a b c k d) :
    regular a b x ∨ regular c b x := by
  have ha := Reg.eigen_analytic ho h.first _ hx
  have hb := Reg.eigen_analytic ho h.second _ hx
  have hc := Reg.eigen_analytic ho h.third _ hx
  by_cases hz : gradient (shear a b k) x = 0
  · rw [shear_grad ha hb] at hz
    have h₀ : planeRank c b a x := by
      unfold planeRank
      rw [show ({gradient c x,gradient b x,gradient a x} : Set Point) =
        {gradient a x,gradient b x,gradient c x} from by ext; simp; tauto]
      exact h.rank x hx
    right
    apply regular_of_dependence h₀ (r := 0) (s := -k)
    rw [zero_smul,zero_add,neg_smul]
    exact eq_neg_of_add_eq_zero_left hz
  obtain ⟨t,ht⟩ := dependent ha hb hc hz (he x hx)
  exact Or.inl (regular_of_dependence (h.rank x hx) ht)

lemma regular_iff (h : Triple B a b c μ ν σ) (ho : IsOpen B) (hx : x ∈ B)
    (he : Coefficient B a b c k d) :
    regular a b x ↔ gradient (shear a b k) x ≠ 0 := by
  have ha := Reg.eigen_analytic ho h.first _ hx
  have hb := Reg.eigen_analytic ho h.second _ hx
  refine ⟨fun hr => shear_nonzero ha hb hr k,?_⟩
  intro hz
  obtain ⟨t,ht⟩ := dependent ha hb (Reg.eigen_analytic ho h.third _ hx) hz (he x hx)
  exact regular_of_dependence (h.rank x hx) ht

end Heat.Helmholtz.Cylinder
