module

public import Heat.Helmholtz.HorizontalDegree

@[expose] public section

/-! Eliminate the squared expansion U from the curvature identities.
The resulting polynomial identity has a nonzero term of degree sixteen. -/

noncomputable section
namespace Heat.Helmholtz.Fiber
open Flows Real Matrix Set Filter MeasureTheory
open scoped Topology ContDiff


namespace Elimination

def leading (N : Field3) (s L P : Scalar) :=
  (fun _ => (6:ℝ)) * (s * adv N L) - (fun _ => (12:ℝ))*P - (fun _ => (2:ℝ))*L

def lower (N : Field3) (s L P R : Scalar) :=
  (fun _ => (2:ℝ))*(((fun _ => (3:ℝ))*P+L)*L) -
    (fun _ => (3:ℝ))*(R*R) - (fun _ => (9:ℝ))*(R*(s*adv N R))

def result (A B L R : Scalar) :=
  (fun _ => (4:ℝ))*(B*B) + (fun _ => (4:ℝ))*(L*(A*B)) +
  (fun _ => (3:ℝ))*((R*R)*(A*A))

lemma scalar_zero {s l r u p l' r' u' : ℝ} (e : 4*u*(l-u) = 3*r^2)
    (d : 4*(u'*(l-u)+u*(l'-u')) = 3*(r'*r+r*r'))
    (h : 3*s*u' = 3*p+l-u) {a b : ℝ}
    (ea : a = 6*(s*l') - 12*p - 2*l)
    (eb : b = 2*((3*p+l)*l)-3*(r*r)-9*(r*(s*r'))) :
    4*(b*b)+4*(l*(a*b))+3*((r*r)*(a*a)) = 0 := by
  have hz : a*u + b = 0 := by
    rw [ea,eb]
    linear_combination 3*s/2*d - 2*(l-2*u)*h + e
  rw [show b = -(a*u) by linarith]
  linear_combination -(a^2)*e

variable {N : Field3} {x : Point} {s L P U R : Scalar} {l : ℝ}

lemma diff (N : Field3) (ha : AnalyticAt ℝ U x) (hb : AnalyticAt ℝ L x)
    (hc : AnalyticAt ℝ R x)
    (e : ∀ᶠ y in 𝓝 x, 4*U y*(L y-U y) = 3*R y^2) :
    4*(adv N U x*(L x-U x)+U x*(adv N L x-adv N U x)) =
      3*(adv N R x*R x+R x*adv N R x) := by
  have h : (fun y => 4*(U y*(L y-U y))) =ᶠ[𝓝 x] fun y => 3*(R y*R y) := by
    filter_upwards [e] with y hy
    simpa only [sq,mul_assoc] using hy
  have he := D_congr (N x) h
  rw [D_mul _ analyticAt_const (anaMul ha (anaSub hb ha)),D_const,D_mul _ ha (anaSub hb ha),
    D_sub _ hb ha,D_mul _ analyticAt_const (anaMul hc hc),D_const,D_mul _ hc hc] at he
  simpa only [zero_mul,zero_add] using! he

lemma relation (N : Field3) (ha : AnalyticAt ℝ U x) (hb : AnalyticAt ℝ L x)
    (hc : AnalyticAt ℝ R x)
    (e : ∀ᶠ y in 𝓝 x, 4*U y*(L y-U y) = 3*R y^2)
    (h : ∀ᶠ y in 𝓝 x, 3*s y*adv N U y = 3*P y + L y - U y) :
    result (leading N s L P) (lower N s L P R) L R =ᶠ[𝓝 x] 0 := by
  filter_upwards [ha.eventually_analyticAt,hb.eventually_analyticAt,hc.eventually_analyticAt,
    eventually_eventually_nhds.mpr e,h] with y hy hy' hy'' he h'
  exact scalar_zero he.self_of_nhds (diff N hy hy' hy'' he) h' rfl rfl

lemma top (hs : Grade N x 1 s 1) (hl : Grade N x 4 L l)
    (hp : Grade N x 4 P 0) (hr : Grade N x 4 R 0) :
    Grade N x 16 (result (leading N s L P) (lower N s L P R) L R) (192*l^4) := by
  have ha : Grade N x 4 (leading N s L P) (22*l) :=
    ((((hs.mul hl.lower).scale 6).sub (hp.scale 12)).sub (hl.scale 2)).adjust (by norm_num; ring)
  have hb : Grade N x 8 (lower N s L P R) (2*l^2) :=
    ((((((hp.scale 3).add hl).mul hl).scale 2).sub ((hr.mul hr).scale 3)).sub
      ((hr.mul (hs.mul hr.lower)).scale 9)).adjust (by norm_num; ring)
  exact ((((hb.mul hb).scale 4).add ((hl.mul (ha.mul hb)).scale 4)).add
    (((hr.mul hr).mul (ha.mul ha)).scale 3)).adjust (by ring)

theorem leading_zero (hs : Grade N x 1 s 1) (hl : Grade N x 4 L l)
    (hp : Grade N x 4 P 0) (hr : Grade N x 4 R 0) (ha : AnalyticAt ℝ U x)
    (e : ∀ᶠ y in 𝓝 x, 4*U y*(L y-U y) = 3*R y^2)
    (h : ∀ᶠ y in 𝓝 x, 3*s y*adv N U y = 3*P y + L y - U y) : l = 0 := by
  have hz := (top hs hl hp hr).vanish (relation N ha hl.ana hr.ana e h)
  by_contra hn
  exact (mul_ne_zero (by norm_num) (pow_ne_zero _ hn)) hz

end Elimination

end Heat.Helmholtz.Fiber
