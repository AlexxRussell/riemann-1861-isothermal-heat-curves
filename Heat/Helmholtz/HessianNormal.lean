module

public import Heat.Helmholtz.HessianRatio

@[expose] public section

/-! The two pivot choices for a constant singular Hessian direction give the projective normal on the whole label neighbourhood. -/

noncomputable section
namespace Heat.Helmholtz.Branch
open Flows Real Matrix Set Filter
open scoped Topology ContDiff

open Bivariate (step step_analytic step_second normal_steps normal_coord discriminant)
open Fiber (PlaneProfile PlaneAtlas)
open Heat.Helmholtz.Invertible (GraphAt Patch)

variable {p : Point} {a b c : Scalar} {F A : Labels → ℝ} {v w z : Labels}
  {B : Set Point} {μ ν σ : ℝ} {N : Labels → Point} {i : Fin 3}


lemma rank_one_eq {u g r k : ℝ} (hd : u*r - g^2 = 0) (hn : u ≠ 0) (he : g/u = k) :
    2*g = u*(2*k) ∧ r = u*k^2 := by
  subst k
  constructor
  · field_simp
  field_simp
  linear_combination hd

lemma normal_fixed (hp : PlaneProfile a b c μ ν σ p i N A F) (ho : IsOpen B) (hx : p ∈ B)
    (hn : ¬ ∃ x ∈ B, Umbilic.MovingAt a b c x)
    (hs : ∀ᶠ z in 𝓝 (pair a b p), Null.detH F z = 0)
    (hi : normal F (pair a b p) i ≠ 0) :
    ∃ (j : Fin 3) (P : Point), discriminant P = 0 ∧
      ∀ᶠ z in 𝓝 (pair a b p), normal F z = normal F z j • P := by
  have hh (q : Labels) (hq : AnalyticAt ℝ F q) (hd : Null.detH F q = 0) :
      step e₁ (step e₁ F) q * step e₂ (step e₂ F) q - (step e₁ (step e₂ F) q)^2 = 0 := by
    simpa only [Null.detH,step_second _ _ hq] using hd
  by_cases he : step e₁ (step e₁ F) (pair a b p) ≠ 0
  · obtain ⟨k,hk⟩ := still hp ho hx hn hs (v := e₁) (w := e₂) (Or.inl ⟨rfl,rfl⟩) he
    refine ⟨0,![1,2*k,k^2],by simp [discriminant]; ring,?_⟩
    filter_upwards [hp.analytic.eventually_analyticAt,hs,hk,
      (step_analytic (step_analytic hp.analytic e₁) e₁).continuousAt.eventually_ne he]
      with q hq hd hk ht
    obtain ⟨h₁,h₂⟩ := rank_one_eq (hh q hq hd) ht hk
    rw [normal_steps hq]
    exact Quadratic.three_coords (mul_one _).symm h₁ h₂
  have ht : step e₂ (step e₂ F) (pair a b p) ≠ 0 := by
    intro ht
    have hd := hh _ hp.analytic hs.self_of_nhds
    have h₀ := not_not.mp he
    have hm : step e₁ (step e₂ F) (pair a b p) = 0 := by simpa [h₀] using hd
    rw [normal_steps hp.analytic,h₀,hm,ht] at hi
    fin_cases i <;> simp at hi
  obtain ⟨k,hk⟩ := still hp ho hx hn hs (v := e₂) (w := e₁) (Or.inr ⟨rfl,rfl⟩) ht
  refine ⟨2,![k^2,2*k,1],by simp [discriminant]; ring,?_⟩
  filter_upwards [hp.analytic.eventually_analyticAt,hs,hk,
    (step_analytic (step_analytic hp.analytic e₂) e₂).continuousAt.eventually_ne ht]
    with q hq hd hk ht
  have hv : step e₂ (step e₁ F) q = step e₁ (step e₂ F) q := by
    rw [step_second _ _ hq,step_second _ _ hq]
    exact (hq.contDiffAt (n := 2) |>.isSymmSndFDerivAt (by simp)).eq e₂ e₁
  rw [Symbol.direction,hv] at hk
  have h := hh q hq hd
  rw [mul_comm] at h
  obtain ⟨h₁,h₂⟩ := rank_one_eq h ht hk
  rw [normal_steps hq]
  exact Quadratic.three_coords h₂ h₁ (mul_one _).symm

end Heat.Helmholtz.Branch
