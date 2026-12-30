module

public import Heat.Helmholtz.InputsShear

@[expose] public section

/-! Pull analytic germs along a shear and back. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace Parametric
open Null (germs)
open Line (evaluate)
open Realize (ringAt Compatible Send Transfer)
open Ray (Univariate)
open Heat.Helmholtz.Rational.Cauchy (First)
variable {Ω : Type} {I J K : Type} {p : Ω → Point} {a : K → Batch p}
  {x : Ω} {o : Point} {i l : Fin 3} {m n k : ℕ}

open MvPolynomial (pderiv)
open Fibre (pointAt sample)
open Ray (data data_succ keep_known)
variable {b : Fin n → K} {s : I → Batch p} {t : J → Batch p} {f : Batch p}

variable {Ω' Ω'' : Type} {ρ : Ω' → Ω}

open Null (rep atPoint diff)
variable {z : Point} {A : Scalar} {r : ℤ}

def move (e : shear r z = o) : germs o →+* germs z where
  toFun f := ⟨f.val.compTendsto (shear r) (show Tendsto (shear r) (𝓝 z) (𝓝 o) by
    rw [←e]
    exact (shear_analytic r z).continuousAt.tendsto),by
      obtain ⟨A,hA,rfl⟩ := rep f
      have h : AnalyticAt ℝ A (shear r z) := by rwa [e]
      exact ⟨A ∘ shear r,h.comp (shear_analytic r z),rfl⟩⟩
  map_one' := rfl
  map_zero' := rfl
  map_add' f g := by
    obtain ⟨F,hF,rfl⟩ := rep f
    obtain ⟨G,hG,rfl⟩ := rep g
    rfl
  map_mul' f g := by
    obtain ⟨F,hF,rfl⟩ := rep f
    obtain ⟨G,hG,rfl⟩ := rep g
    rfl

lemma move_shows (e : shear r z = o) {f : germs o} (ha : Fibre.Shows A f) :
    Fibre.Shows (A ∘ shear r) (move e f) := by
  subst o
  obtain ⟨ha,rfl⟩ := ha
  exact ⟨ha.comp (shear_analytic _ _),rfl⟩

lemma move_value (e : shear r z = o) (f : germs o) :
    evaluate z (move e f) = evaluate o f := by
  subst o
  obtain ⟨A,ha,rfl⟩ := rep f
  rfl

lemma move_twice (e : shear r z = o) (e' : shear (-r) o = z) (f : germs o) :
    move e' (move e f) = f := by
  obtain ⟨A,hA,rfl⟩ := rep f
  obtain ⟨h,h'⟩ := move_shows e'
    (move_shows e (show Fibre.Shows A (Null.atPoint hA) from ⟨hA,rfl⟩))
  rw [←h',Null.eq_iff]
  exact Eventually.of_forall fun y => congrArg A (shear_restore _ _)

lemma move_deriv (e : shear r z = o) (f : germs o) (v : Point) :
    diff v (move e f) = move e (diff (shear r v) f) := by
  subst o
  obtain ⟨A,ha,rfl⟩ := rep f
  apply (Null.eq_iff (anaD (ha.comp (shear_analytic r z)) v)
    ((anaD ha (shear r v)).comp (shear_analytic r z))).mpr
  filter_upwards [(shear_analytic r z).continuousAt.eventually ha.eventually_analyticAt] with y hy
  change fderiv ℝ (A ∘ shear r) y v = fderiv ℝ A (shear r y) (shear r v)
  rw [fderiv_comp y hy.differentiableAt (shear_analytic r y).differentiableAt,
    ContinuousLinearMap.comp_apply,←shear_diff r y v]
  rfl

end Parametric

end Heat.Helmholtz.Rational
