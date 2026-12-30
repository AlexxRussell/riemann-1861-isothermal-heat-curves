module

public import Heat.Helmholtz.GlobalDistance

@[expose] public section

/-! A regular transnormal Helmholtz mode is precisely a monotone distance profile, globally on the connected domain. -/

noncomputable section
namespace Heat.Helmholtz
open Flows Matrix Set Filter
open scoped Topology ContDiff

variable {B : Set Point} {a b c : Scalar} {μ ν σ d z : ℝ}
  {p : Point} {A : Support} {F : ℝ → ℝ}

lemma DistanceLabel.transnormal (h : DistanceLabel B A z) (ho : IsOpen B)
    (hf : RadialProfile B a μ A z F) : ¬ Active B a (speedSq a) := by
  rintro ⟨x,hx,hx'⟩
  let W := fun r => deriv F r * deriv F r
  have he : speedSq a =ᶠ[𝓝 x] W ∘ A.dist z := by
    filter_upwards [ho.eventually_mem hx] with y hy
    rw [speedSq,h.gradient_formula ho hy hf,smul_dotProduct,dotProduct_smul,
      Support.unit_grad h.valid (h.regular _ hy),smul_eq_mul,smul_eq_mul,mul_one]
    rfl
  have h₁ := (hf.analytic _ (mem_image_of_mem _ hx)).deriv
  have hw : AnalyticAt ℝ W (A.dist z x) := h₁.mul h₁
  apply hx'
  rw [grad_congr he,Weighted.grad_scalar (h.ana hx).differentiableAt hw.differentiableAt,
    h.gradient_formula ho hx hf,map_smul,map_smul,LinearMap.smul_apply,cross_self,
    smul_zero,smul_zero]

lemma transnormal_support (ho : IsOpen B) (hc : IsPreconnected B) (hn : B.Nonempty)
    (ha : EigenOn B a μ) (hr : ∀ x ∈ B, gradient a x ≠ 0) (hd : ¬ Active B a (speedSq a)) :
    ∃ A, DistanceLabel B A 0 ∧ ∀ x ∈ B, A.aligns a x := by
  obtain ⟨x,hx⟩ := hn
  have h := Reg.eigen_analytic ho ha
  have hs := dependent_basic ho hx (h x hx) (anaDot (anaGrad (h x hx)) (anaGrad (h x hx)))
    (hr _ hx) hd
  obtain ⟨y,hy,_,A,hA,hg⟩ := (sheet_of_eigen ha ho hx (hr _ hx) hs).standard_germ ho hx
  have hal : ∀ y ∈ B, A.aligns a y := by
    apply A.extend hc hy h
    filter_upwards [hg] with z hz
    obtain ⟨r,hr⟩ := hz
    rw [Support.aligns,hr,map_smul,cross_self,smul_zero]
  refine ⟨A,⟨hA,?_⟩,hal⟩
  exact fun z hz hz' => hr z hz (Support.critical hA (h _ hz)
    ((ho.eventually_mem hz).mono hal) hz')

theorem transnormal_distance_iff (ho : IsOpen B) (hc : IsPreconnected B) (hn : B.Nonempty) :
    EigenOn B a μ ∧ (∀ x ∈ B, gradient a x ≠ 0) ∧ ¬ Active B a (speedSq a) ↔
      ∃ A F, DistanceLabel B A 0 ∧ RadialProfile B a μ A 0 F ∧
        ∀ r ∈ A.dist 0 '' B, deriv F r ≠ 0 := by
  constructor
  · rintro ⟨ha,hr,hd⟩
    obtain ⟨A,hA,he⟩ := transnormal_support ho hc hn ha hr hd
    obtain ⟨F,hF⟩ := hA.descend ho hc ha he
    refine ⟨A,F,hA,hF,?_⟩
    rintro _ ⟨x,hx,rfl⟩ h
    exact hr x hx (by rw [hA.gradient_formula ho hx hF,h,zero_smul])
  rintro ⟨A,F,hA,hF,hd⟩
  refine ⟨hA.eigen ho hF,fun x hx => ?_,hA.transnormal ho hF⟩
  rw [hA.gradient_formula ho hx hF]
  exact smul_ne_zero (hd _ (mem_image_of_mem _ hx)) (Support.grad_ne hA.valid (hA.regular _ hx) 0)

end Heat.Helmholtz
