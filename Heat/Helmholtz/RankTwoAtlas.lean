module

public import Heat.Helmholtz.ProfileSystem

@[expose] public section

/-! A normalized ordinary chart for every class-four triple at a
generic point. The third mode is recovered from two linear equations
on the label plane, with explicit transformed affine drift. -/

noncomputable section
namespace Heat.Helmholtz.Fiber
open Flows Real Matrix Set Filter MeasureTheory
open scoped Topology ContDiff


def diagonal (μ ν : ℝ) (z : Labels) : Labels := ![μ*z 0, ν*z 1]
def sheared (μ ν : ℝ) (z : Labels) : Labels := ![μ*z 0, μ*z 0+ν*(z 1-z 0)]

def Reduced (a b c : Scalar) (μ : ℝ) (W : Labels → Labels) (x : Point) : Prop :=
  ∃ C D F, Ordinary a b x C D W ∧ AnalyticAt ℝ F (pair a b x) ∧
    c =ᶠ[𝓝 x] F ∘ pair a b ∧ ∀ᶠ q in 𝓝 (pair a b x), FlowEquation C D W F μ q

def Atlas (a b c : Scalar) (μ ν ρ : ℝ) (x : Point) : Prop :=
  Reduced a b c ρ (diagonal μ ν) x ∨ Reduced b a c ρ (diagonal ν μ) x ∨
    Reduced a (a+b) c ρ (sheared μ ν) x

variable {a b c : Scalar} {x : Point} {B : Set Point} {μ ν ρ : ℝ} {W : Labels → Labels}

lemma analytic_diagonal (μ ν : ℝ) (z : Labels) : AnalyticAt ℝ (diagonal μ ν) z := by
  apply ContDiffAt.analyticAt
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i <;> simp [diagonal] <;> fun_prop

lemma analytic_sheared (μ ν : ℝ) (z : Labels) : AnalyticAt ℝ (sheared μ ν) z := by
  apply ContDiffAt.analyticAt
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i <;> simp [sheared] <;> fun_prop

lemma Ordinary.mode {C D : Labels → Point} {c : Scalar} (h : Ordinary a b x C D W)
    (ha : Basic (tangent a b) x c) (he : ∀ᶠ y in 𝓝 x, laplacian c y = ρ*c y) :
    ∃ F, AnalyticAt ℝ F (pair a b x) ∧ c =ᶠ[𝓝 x] F ∘ pair a b ∧
      ∀ᶠ q in 𝓝 (pair a b x), FlowEquation C D W F ρ q := by
  obtain ⟨F,hF,hf⟩ := h.submersion.factor ha
  refine ⟨F,hF,hf,(h.equivalence hF).mp ?_⟩
  filter_upwards [he,eventually_eventually_nhds.mpr hf] with y hy hy'
  rw [← lap_congr hy',hy,hy'.self_of_nhds]
  rfl

lemma direct_ordinary (ho : IsOpen B) (hx : x ∈ B) (ha : EigenOn B a μ)
    (hb : EigenOn B b ν) (hr : RegularLine a b x) :
    ∃ C D, Ordinary a b x C D (diagonal μ ν) := by
  obtain ⟨C,D,hcd⟩ := hr.normal
  refine ⟨C,D,hcd,analytic_diagonal _ _ _,?_⟩
  filter_upwards [ho.mem_nhds hx] with y hy
  simp [drift,diagonal,pair,ha.2 y hy,hb.2 y hy]

lemma shear_ordinary (ho : IsOpen B) (hx : x ∈ B) (ha : EigenOn B a μ)
    (hb : EigenOn B b ν) (hr : RegularLine a (a+b) x) :
    ∃ C D, Ordinary a (a+b) x C D (sheared μ ν) := by
  obtain ⟨C,D,hcd⟩ := hr.normal
  refine ⟨C,D,hcd,analytic_sheared _ _ _,?_⟩
  filter_upwards [ho.mem_nhds hx] with y hy
  have hl := lap_affine (Reg.eigen_analytic ho ha y hy).contDiffAt
    (Reg.eigen_analytic ho hb y hy).contDiffAt 1 1 0
  change laplacian (mix a b 1 1) y = _ at hl
  rw [mix_sum] at hl
  simp [drift,sheared,pair,hl,ha.2 y hy,hb.2 y hy]

lemma triple_basic (h : Triple B a b c μ ν ρ) (ho : IsOpen B) (hx : x ∈ B)
    (hr : regular a b x) : Basic (tangent a b) x c := by
  have ha := Reg.eigen_analytic ho h.first
  have hb := Reg.eigen_analytic ho h.second
  have hc := Reg.eigen_analytic ho h.third
  refine ⟨hc x hx,?_⟩
  filter_upwards [ho.mem_nhds hx,
    (anaTangent (ha x hx) (hb x hx)).continuousAt.eventually_ne hr] with y hy hyr
  exact Z_third (hc y hy) (h.rank y hy) hyr

lemma direct (h : Triple B a b c μ ν ρ) (ho : IsOpen B)
    (hx : x ∈ B) (hr : RegularLine a b x) : Reduced a b c ρ (diagonal μ ν) x := by
  obtain ⟨C,D,h'⟩ := direct_ordinary ho hx h.first h.second hr
  obtain ⟨F,hf,he⟩ := h'.mode (triple_basic h ho hx hr.reg)
    ((ho.eventually_mem hx).mono h.third.2)
  exact ⟨C,D,F,h',hf,he⟩

lemma shear_tangent (ha : AnalyticAt ℝ a x) (hb : AnalyticAt ℝ b x) :
    tangent a (a+b) x = tangent a b x := by
  have hg : gradient (a+b) x = gradient a x + gradient b x := by
    have hh := grad_affine ha.differentiableAt hb.differentiableAt 1 1 0
    change gradient (mix a b 1 1) x = _ at hh
    simpa only [mix_sum,one_smul] using hh
  rw [tangent,hg,map_add,cross_self,zero_add,tangent]

lemma shear (h : Triple B a b c μ ν ρ) (ho : IsOpen B)
    (hx : x ∈ B) (hr : RegularLine a (a+b) x) : Reduced a (a+b) c ρ (sheared μ ν) x := by
  have ha := Reg.eigen_analytic ho h.first
  have hb := Reg.eigen_analytic ho h.second
  have ht (y) (hy : y ∈ B) := shear_tangent (ha y hy) (hb y hy)
  have hreg : regular a b x := (ht x hx).symm.trans_ne hr.reg
  have hc := triple_basic h ho hx hreg
  obtain ⟨C,D,h'⟩ := shear_ordinary ho hx h.first h.second hr
  have hb' : Basic (tangent a (a+b)) x c := by
    refine ⟨hc.ana,?_⟩
    filter_upwards [ho.mem_nhds hx,hc.flat] with y hy hy'
    rw [adv,ht y hy]
    exact hy'
  obtain ⟨F,hf,he⟩ := h'.mode hb' ((ho.eventually_mem hx).mono h.third.2)
  exact ⟨C,D,F,h',hf,he⟩

theorem generic_atlas (h : Triple B a b c μ ν ρ) (ho : IsOpen B)
    (hc : IsPreconnected B) (hr : pairRank B a b = 2) : Generic B (Atlas a b c μ ν ρ) := by
  apply (generic_choice ho hc h.first h.second h.distinct.1 hr).imp
  intro x hx he
  rcases he with e|e|e
  · exact .inl (direct h ho hx e)
  · exact .inr (.inl (direct (swapTriple h) ho hx e))
  · exact .inr (.inr (shear h ho hx e))

end Heat.Helmholtz.Fiber
