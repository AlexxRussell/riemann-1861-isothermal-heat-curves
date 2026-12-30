module

public import Heat.Helmholtz.HessianLift

@[expose] public section

/-! A moving singular profile cannot have a fixed Gram normal. -/

noncomputable section
namespace Heat.Helmholtz.Branch
open Flows Real Matrix Set Filter
open scoped Topology ContDiff

open Bivariate (step step_analytic step_second normal_steps normal_coord discriminant)
open Fiber (PlaneProfile PlaneAtlas)
open Heat.Helmholtz.Invertible (GraphAt Patch)

variable {p : Point} {a b c : Scalar} {F A : Labels → ℝ} {v w z : Labels}
  {B : Set Point} {μ ν σ : ℝ} {N : Labels → Point} {i : Fin 3}


def pivot (v : Labels) : Fin 3 := if v = e₁ then 0 else 2

lemma entries (hf : AnalyticAt ℝ F z) (hv : Symbol.Ordered v w) :
    normal F z (pivot v) = step v (step v F) z ∧
    normal F z 1 = 2*step v (step w F) z := by
  have h : e₂ ≠ e₁ := by intro e; have := congrFun e 0; norm_num [e₁,e₂] at this
  rw [normal_steps hf]
  rcases hv with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · simp [pivot]
  rw [show pivot e₂ = 2 from by simp [pivot,h]]
  refine ⟨rfl,?_⟩
  change 2*step e₁ (step e₂ F) z = _
  rw [step_second _ _ hf,step_second _ _ hf,
    (hf.contDiffAt (n := 2) |>.isSymmSndFDerivAt (by simp)).eq e₁ e₂]

lemma ratio (hf : AnalyticAt ℝ F z) (hv : Symbol.Ordered v w)
    (hn : step v (step v F) z ≠ 0) {P : Point} {r : ℝ} (he : normal F z = r • P) :
    Symbol.direction F v w z = P 1 / (2*P (pivot v)) := by
  obtain ⟨h₁,h₂⟩ := entries hf hv
  rw [he,Pi.smul_apply,smul_eq_mul] at h₁ h₂
  have hm := h₁.trans_ne hn
  have hd := right_ne_zero_of_mul hm
  apply (div_eq_div_iff hn (mul_ne_zero two_ne_zero hd)).mpr
  rw [← h₁]
  linear_combination -(P (pivot v))*h₂

lemma not_moving (hp : PlaneProfile a b c μ ν σ p i N A F) (ho : IsOpen B)
    (hx : p ∈ B) (hn : Fiber.Singular.FixedNormal B a b) :
    ¬ Symbol.Moving F v w (pair a b p) := by
  intro hm
  obtain ⟨P,hP⟩ := hn
  have he : Symbol.direction F v w =ᶠ[𝓝 (pair a b p)] fun _ => P 1 / (2*P (pivot v)) := by
    filter_upwards [normal_plane hp ho hx hP,hp.analytic.eventually_analyticAt,
      (step_analytic (step_analytic hp.analytic v) v).continuousAt.eventually_ne hm.nonzero]
      with z hz hf hi
    obtain ⟨r,hr⟩ := hz
    exact ratio hf hm.order hi hr
  exact hm.varies (by rw [he.fderiv_eq]; simp)

lemma no_rotation (ht : Triple B a b c μ ν σ) (ho : IsOpen B)
    (hc : IsPreconnected B) (hr : RankCase B a b c 3)
    (hn : Fiber.Singular.FixedNormal B a b) (hx : p ∈ B) : ¬ Umbilic.MovingAt a b c p := by
  rintro ⟨F,v,w,hf,hg,hm⟩
  have hq := (Null.ana_pair (Reg.eigen_analytic ho ht.first _ hx)
    (Reg.eigen_analytic ho ht.second _ hx)).continuousAt
  have hh := (hq.eventually hf.eventually_analyticAt).and
    ((eventually_eventually_nhds.mpr hg).and (hq.eventually (Umbilic.moving_near hf hm)))
  obtain ⟨y,hy,⟨hf,hg,hm⟩,i,N,A,hs⟩ := touching ht ho hc hr hx hh
  exact not_moving (lift ho hy ht hs hf hg) ho hy hn hm

end Heat.Helmholtz.Branch
