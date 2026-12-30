module

public import Heat.Flows.Quadratic

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


/-! Computing the reduced Laplacian for explicit polynomials in two
labels. These formulas use ordinary coordinate derivatives throughout. -/

namespace Quadratic

variable {f g a v w : Scalar} {r s : ℝ}

/-- The two coefficients of the spatial gradient. -/
def First (f g a v w : Scalar) : Prop :=
  ∀ p i, coordinate i a p = v p * coordinate i f p + w p * coordinate i g p

theorem First.grad (h : First f g a v w) (p : Point) :
    gradient a p = v p • gradient f p + w p • gradient g p := funext (h p)

theorem trace_from_first (hf : OfDegreeTwo f r) (hg : OfDegreeTwo g s)
    (hv : Differentiable ℝ v) (hw : Differentiable ℝ w)
    (h : First f g a v w) {xx xy yx yy : Scalar}
    (h₁ : First f g v xx xy) (h₂ : First f g w yx yy) (p : Point) :
    laplacian a p =
      xx p * gram f g p 0 + (xy p + yx p) * gram f g p 1 + yy p * gram f g p 2 +
      v p * r + w p * s := by
  have hd (i : Fin 3) :
      coordinate i (coordinate i a) p =
        (xx p * coordinate i f p + xy p * coordinate i g p) * coordinate i f p +
        v p * coordinate i (coordinate i f) p +
        ((yx p * coordinate i f p + yy p * coordinate i g p) * coordinate i g p +
        w p * coordinate i (coordinate i g) p) := by
    have he : coordinate i a = fun z => v z * coordinate i f z + w z * coordinate i g z :=
      funext (fun z => h z i)
    rw [he]
    have hdf := partial_at' (p := p) (partial_at_diff hf.smooth.contDiffAt i) i
    have hdg := partial_at' (p := p) (partial_at_diff hg.smooth.contDiffAt i) i
    have t := ((partial_exists hv i p).fun_mul hdf).fun_add ((partial_exists hw i p).fun_mul hdg)
    rw [h₁ p i,h₂ p i] at t
    apply coordinate_of_deriv
    simpa only [Function.update_eq_self] using t
  change laplacian a p = _
  have lf := hf.lap p
  have lg := hg.lap p
  rw [← lf,← lg]
  simp only [laplacian,Pi.add_apply,hd,gram,dot₃,gradient,Matrix.cons_val]
  ring

macro "label_deriv " hf:term:max hg:term:max : tactic =>
  `(tactic|
    (intro p i
     have hd₁ := partial_exists $hf i p
     have hd₂ := partial_exists $hg i p
     apply coordinate_of_deriv
     apply HasDerivAt.congr_deriv
     · repeat' first
       | exact hasDerivAt_const _ _
       | exact hd₁
       | exact hd₂
       | apply HasDerivAt.fun_add
       | apply HasDerivAt.fun_sub
       | apply HasDerivAt.fun_pow
       | apply HasDerivAt.fun_mul
       | apply HasDerivAt.fun_neg
     · norm_num [Function.update_eq_self,npowRec] <;> ring))

def quadraticForm (U V W M N : ℝ) (f g : Scalar) (p : Point) :=
  U * f p ^ 2 + 2 * V * f p * g p + W * g p ^ 2 + M * f p + N * g p

def coeff (U V M : ℝ) (f g : Scalar) (p : Point) := 2*U*f p + 2*V*g p + M

lemma quadratic_first (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (U V W M N : ℝ) :
    First f g (quadraticForm U V W M N f g) (coeff U V M f g) (coeff V W N f g) := by
  unfold quadraticForm coeff
  label_deriv hf hg

lemma coeff_first (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (U V M : ℝ) :
    First f g (coeff U V M f g) (fun _ => 2*U) (fun _ => 2*V) := by
  unfold coeff
  label_deriv hf hg

theorem quadratic_lap (hf : OfDegreeTwo f r) (hg : OfDegreeTwo g s) (U V W M N : ℝ) (p : Point) :
    laplacian (quadraticForm U V W M N f g) p =
      2*U*gram f g p 0 + 4*V*gram f g p 1 + 2*W*gram f g p 2 +
        coeff U V M f g p * r + coeff V W N f g p * s := by
  have hd := hf.smooth.differentiable (by decide)
  have he := hg.smooth.differentiable (by decide)
  have h (a b c : ℝ) : Differentiable ℝ (coeff a b c f g) :=
    ((differentiable_const _).mul hd |>.add ((differentiable_const _).mul he)).add (differentiable_const _)
  rw [trace_from_first hf hg (h U V M) (h V W N) (quadratic_first hd he U V W M N)
    (coeff_first hd he _ _ _) (coeff_first hd he _ _ _)]
  ring


def cubicForm (V M : ℝ) (f g : Scalar) (p : Point) :=
  f p^3 + 3*V * f p * g p^2 + M * g p

def cubicLeft (V : ℝ) (f g : Scalar) (p : Point) := 3*f p^2 + 3*V*g p^2
def cubicRight (V M : ℝ) (f g : Scalar) (p : Point) := 6*V*f p*g p + M

lemma cubic_first (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (V M : ℝ) :
    First f g (cubicForm V M f g) (cubicLeft V f g) (cubicRight V M f g) := by
  unfold cubicForm cubicLeft cubicRight
  label_deriv hf hg

lemma cubic_left (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (V : ℝ) :
    First f g (cubicLeft V f g) (fun p => 6*f p) (fun p => 6*V*g p) := by
  unfold cubicLeft
  label_deriv hf hg

lemma cubic_right (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (V M : ℝ) :
    First f g (cubicRight V M f g) (fun p => 6*V*g p) (fun p => 6*V*f p) := by
  unfold cubicRight
  label_deriv hf hg

theorem cubic_lap (hf : OfDegreeTwo f r) (hg : OfDegreeTwo g s) (V M : ℝ) (p : Point) :
    laplacian (cubicForm V M f g) p =
      6*f p*gram f g p 0 + 12*V*g p*gram f g p 1 + 6*V*f p*gram f g p 2 +
        cubicLeft V f g p * r + cubicRight V M f g p * s := by
  have hd := hf.smooth.differentiable (by decide)
  have he := hg.smooth.differentiable (by decide)
  have hv : Differentiable ℝ (cubicLeft V f g) :=
    ((differentiable_const _).mul (hd.pow 2)).add ((differentiable_const _).mul (he.pow 2))
  have hw : Differentiable ℝ (cubicRight V M f g) :=
    (((differentiable_const _).mul hd).mul he).add (differentiable_const _)
  rw [trace_from_first hf hg hv hw (cubic_first hd he V M)
    (cubic_left hd he V) (cubic_right hd he V M)]
  ring

theorem cubic_smooth (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (V M : ℝ) :
    ContDiff ℝ 2 (cubicForm V M f g) :=
  ((hf.pow 3).add ((contDiff_const.mul hf).mul (hg.pow 2))).add (contDiff_const.mul hg)

theorem quadratic_smooth (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (U V W M N : ℝ) :
    ContDiff ℝ 2 (quadraticForm U V W M N f g) :=
  ((((contDiff_const.mul (hf.pow 2)).add ((contDiff_const.mul hf).mul hg)).add
    (contDiff_const.mul (hg.pow 2))).add (contDiff_const.mul hf)).add (contDiff_const.mul hg)

end Quadratic
end Heat.Flows
