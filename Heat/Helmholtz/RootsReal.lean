module

public import Heat.Helmholtz.RootsCouple

@[expose] public section

/-! The exceptional characteristic is strictly nonreal and belongs to a positive definite direction. -/

noncomputable section
namespace Heat.Helmholtz.Roots
open Flows Real Matrix Set Filter
open scoped Topology ContDiff

open Recovery (Harmonic)
open Singular (Vec3 Mat3 Ten3 part trans rad size)

open Recovery (Cube)
open Singular (Form bil contract skew shear horiz)

variable {R S : Cube} {A B P Q : Point} {z w a b c : ℂ}

open Recovery (Model Law System Rows Kernel)
open Null (germs)
open Line (evaluate)
open Singular (seed derivative pivot seed_dot)
open Umbilic (H walk)

variable {p : Point} {X Y : Model p} {M : Law}

lemma vec_arm (A B : Point) (t : ℝ) : arm (vec A) (vec B) (↑t : ℂ) = vec (arm A B t) := by
  funext i
  simp [arm,vec]

lemma vec_pencil (L K : Singular.Form) (t : ℝ) :
    pencil L K (↑t : ℂ) = mat (L+t • K) := by
  funext i j
  simp [pencil,mat,vec]

lemma vec_horiz (A B : Point) : horiz (vec A) (vec B) = vec (horiz A B) := by
  funext i
  simp only [horiz,vec_dot,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,vec,
    Complex.ofReal_sub,Complex.ofReal_mul]

lemma vec_skew (A B : Point) (L : Singular.Form) :
    skew (vec A) (vec B) (mat L) = ↑(skew A B L) := by
  simp only [skew,vec_horiz,vec_cross,vec_dot,vec_bil,Complex.ofReal_sub,Complex.ofReal_mul]

lemma vec_shear (A B : Point) (L : Singular.Form) :
    shear (vec A) (vec B) (mat L) = ↑(shear A B L) := by
  simp only [shear,vec_horiz,vec_cross,vec_bil,Complex.ofReal_add]

lemma real_test (h : System M X) (t : ℝ) (hb : off X ↑t ≠ 0) : test X ↑t ≠ 0 := by
  let N := arm (axisA X) (axisB X) t
  let L := formA X + t • formB X
  let m := t-(-2*pivot X-t)
  let f := coeff X.U 1 0+2*t*coeff X.V 1 0
  let g := coeff X.U 0 1+2*t*coeff X.V 0 1
  let a := m*skew N (axisB X) L-area X^2*(g-t*f)
  let b := m*shear N (axisB X) L
  have ha : diag X ↑t = ↑a := by
    simp only [diag,normal,vec_arm,vec_pencil,vec_skew,opp,left,right,a,m,f,g,N,L,
      Complex.ofReal_sub,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_pow,
      Complex.ofReal_neg,Complex.ofReal_ofNat]
  have hc : off X ↑t = ↑b := by
    simp only [off,normal,vec_arm,vec_pencil,vec_shear,opp,b,m,N,L,Complex.ofReal_sub,
      Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_ofNat]
  have hw : radius X ↑t = ↑(N ⬝ᵥ N) := by rw [radius,normal,vec_arm,vec_dot]
  rw [hc] at hb
  have hn := Complex.ofReal_ne_zero.mp hb
  have hh := Singular.normal_pos (N:=N) (B:=axisB X) (by
    rw [show N = _ from rfl,arm_size]
    exact area_ne h)
  rw [test,ha,hc,hw,← Complex.ofReal_pow,← Complex.ofReal_pow,← Complex.ofReal_mul,
    ← Complex.ofReal_add]
  apply Complex.ofReal_ne_zero.mpr
  positivity

lemma nonreal (h : System M X) (hb : off X z ≠ 0) (he : test X z = 0) : z.im ≠ 0 := by
  intro hz
  have hh : z = ↑z.re := by apply Complex.ext <;> simp [hz]
  exact real_test h z.re (hh ▸ hb) (hh ▸ he)

lemma Root.elliptic (hz : Root X z) (hn : z.im ≠ 0) :
    z.re = -pivot X ∧ coeff X.U 0 0 = pivot X ^ 2 + z.im^2 := by
  unfold Root at hz
  have hh := congrArg Complex.im hz
  have hk := congrArg Complex.re hz
  simp [sq] at hh hk
  have hr : z.re = -pivot X := by
    apply mul_right_cancel₀ hn
    linear_combination hh / 2
  rw [hr] at hk
  exact ⟨hr,by linear_combination hk⟩

lemma poly_nonreal (hn : z.im ≠ 0) (he : poly R S z = 0) : R = 0 ∧ S = 0 := by
  have hs : S = 0 := by
    funext i j l
    have hh := congrArg Complex.im (congrFun (congrFun (congrFun he i) j) l)
    simp [poly,ten,mat,vec] at hh
    exact hh.resolve_left hn
  refine ⟨?_,hs⟩
  funext i j l
  have hh := congrFun (congrFun (congrFun he i) j) l
  simpa [poly,hs,ten,mat,vec] using hh

end Heat.Helmholtz.Roots
