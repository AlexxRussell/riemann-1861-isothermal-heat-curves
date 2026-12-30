module

public import Heat.Helmholtz.EnvelopeGlobal

@[expose] public section

/-! The slope is a scalar submersion. The moving intercept and all three
profile functions have intrinsic expressions in spatial coordinates,
allowing their analytic continuations to glue. -/

noncomputable section
namespace Heat.Helmholtz.Fiber
open Flows Real Matrix Set Filter
open scoped Topology ContDiff

namespace Envelope

variable {p : Labels} {x : Point} {T F : Labels → ℝ}

open Bivariate Snapshot

variable {B : Set Point} {I : Set ℝ} {a b w f g : Scalar} {u : ℝ → Scalar} {t s : ℝ}
    {N : Labels → Point} {A : Labels → ℝ}


def slope (f g : Scalar) (x : Point) := wedge f g x 1 / (2 * wedge f g x 0)

def lineHeight (f g : Scalar) (x : Point) := f x + slope f g x*g x

def coefficients (f g w : Scalar) (x : Point) : Labels :=
  Classical.epsilon (fun l : Labels =>
    gradient w x = l 0 • gradient f x + l 1 • gradient g x)

def left (f g w : Scalar) (x : Point) := coefficients f g w x 0
def right (f g w : Scalar) (x : Point) := coefficients f g w x 1
def offset (f g w : Scalar) (x : Point) := w x - (f x * left f g w x + g x * right f g w x)

lemma coefficients_of {r v : ℝ} (hr : regular f g x)
    (he : gradient w x = r • gradient f x + v • gradient g x) :
    left f g w x = r ∧ right f g w x = v := by
  have hh : ∃ l : Labels, gradient w x = l 0 • gradient f x + l 1 • gradient g x :=
    ⟨![r,v],he⟩
  exact unique_coefficients hr ((Classical.epsilon_spec hh).symm.trans he)

lemma slope_ana (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g x)
    (hw : wedge f g x 0 ≠ 0) : AnalyticAt ℝ (slope f g) x :=
  (anaCoord (anaWedge hf hg) 1).div
    (analyticAt_const.mul (anaCoord (anaWedge hf hg) 0)) (mul_ne_zero two_ne_zero hw)

structure Moving (B : Set Point) (a b f g : Scalar) (x : Point) : Prop where
  chart : CurvedAt B a b f g x
  hf : AnalyticAt ℝ f x
  hg : AnalyticAt ℝ g x
  pivot : wedge f g x 0 ≠ 0

structure Law (f g w : Scalar) (x : Point) (P A B C : ℝ → ℝ) : Prop where
  family : Family P A B C (slope f g x)
  first : left f g w =ᶠ[𝓝 x] A ∘ slope f g
  second : right f g w =ᶠ[𝓝 x] B ∘ slope f g
  third : offset f g w =ᶠ[𝓝 x] C ∘ slope f g

variable {P A₁ A₂ A₃ : ℝ → ℝ}

lemma Family.steps (ht : Parameter T p) (hp : SupportLaw T p P)
    (hf : AnalyticAt ℝ F p) (h : Family P A₁ A₂ A₃ (T p))
    (hF : F =ᶠ[𝓝 p] evaluate T A₁ A₂ A₃) :
    step e₁ F =ᶠ[𝓝 p] A₁ ∘ T ∧ step e₂ F =ᶠ[𝓝 p] A₂ ∘ T := by
  have he : Bivariate.atPoint hf =
      label p 0 * substitution ht.ana h.first + label p 1 * substitution ht.ana h.second +
        substitution ht.ana h.third := Subtype.ext hF.germ_eq
  have hx : X (Bivariate.atPoint hf) = substitution ht.ana h.first := by
    rw [X,he,h.linear ht.ana hp]
    simp
  have hy : Y (Bivariate.atPoint hf) = substitution ht.ana h.second := by
    rw [Y,he,h.linear ht.ana hp]
    simp
  exact ⟨Germ.coe_eq.mp (congrArg Subtype.val hx),Germ.coe_eq.mp (congrArg Subtype.val hy)⟩

lemma lift_law (h : Submersion f g x)
    (ht : Parameter T (pair f g x)) (hp : SupportLaw T (pair f g x) P)
    (hs : slope f g =ᶠ[𝓝 x] T ∘ pair f g) (hf : AnalyticAt ℝ F (pair f g x))
    (he : w =ᶠ[𝓝 x] F ∘ pair f g) (hc : Curved T P F (pair f g x)) :
    ∃ A₁ A₂ A₃, Law f g w x P A₁ A₂ A₃ := by
  obtain ⟨A₁,A₂,A₃,hh,hF⟩ := hc
  obtain ⟨h₁,h₂⟩ := hh.steps ht hp hf hF
  have hv : ∀ᶠ y in 𝓝 x, left f g w y = A₁ (slope f g y) ∧
      right f g w y = A₂ (slope f g y) := by
    filter_upwards [h.near,hs,h.pair_cont.eventually h₁,h.pair_cont.eventually h₂,
      h.pair_cont.eventually hf.eventually_analyticAt,eventually_eventually_nhds.mpr he]
      with y hy hy' e₁' e₂' hfy hey
    apply coefficients_of hy.reg
    rw [grad_congr (a:=w) (b:=F ∘ pair f g) hey,
      grad_chain hy.aa.differentiableAt hy.ab.differentiableAt hfy.differentiableAt,
      hy']
    exact congrArg₂ (· + ·) (congrArg (· • gradient f y) e₁')
      (congrArg (· • gradient g y) e₂')
  refine ⟨A₁,A₂,A₃,⟨?_,hv.mono fun _ e => e.1,hv.mono fun _ e => e.2,?_⟩⟩
  · rw [hs.eq_of_nhds]
    exact hh
  filter_upwards [hv,hs,h.pair_cont.eventually hF,he] with y hy hy' ey ey'
  have h₀ : w y = f y*A₁ (T (pair f g y))+g y*A₂ (T (pair f g y))+A₃ (T (pair f g y)) :=
    ey'.trans ey
  simp only [offset,hy.1,hy.2,hy',Function.comp_apply,h₀]
  ring

end Envelope

end Heat.Helmholtz.Fiber
