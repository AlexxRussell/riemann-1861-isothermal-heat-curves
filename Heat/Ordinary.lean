module

public import Heat.Sextic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section

/-! The public statement in ordinary real derivatives, with the zero polynomial included. -/

noncomputable section
namespace Heat
open MvPolynomial

def realize (p : Poly) (x : Point) : ℝ := eval x p

/-- The ordinary derivative along the ith coordinate line. -/
def coordinate (i : Fin 3) (f : Point → ℝ) (x : Point) : ℝ :=
  deriv (fun t : ℝ => f (Function.update x i t)) (x i)

def gradient (f : Point → ℝ) (x : Point) : Point := fun i => coordinate i f x

def laplacian (f : Point → ℝ) : Point → ℝ :=
  coordinate 0 (coordinate 0 f) +
  coordinate 1 (coordinate 1 f) +
  coordinate 2 (coordinate 2 f)

theorem coordinate_derivative (i : Fin 3) (p : Poly) (x : Point) :
    HasDerivAt (fun t : ℝ => realize p (Function.update x i t))
      (realize (pderiv i p) x) (x i) := by
  unfold realize
  induction p using MvPolynomial.induction_on with
  | C c =>
    simpa only [eval_C, pderiv_C, map_zero] using hasDerivAt_const (x i) c
  | add p q hp hq =>
    simpa only [map_add] using! hp.add hq
  | mul_X p j hp =>
    by_cases hij : j = i
    · subst j
      simpa only [map_mul, eval_X, Function.update_self, Function.update_eq_self,
        pderiv_mul, pderiv_X_self, map_add, map_one] using! hp.mul (hasDerivAt_id' (x i))
    · simpa only [map_mul, eval_X, Function.update_of_ne hij, Function.update_eq_self,
        pderiv_mul, pderiv_X_of_ne hij, map_add, map_zero] using!
        hp.mul (hasDerivAt_const (x i) (x j))

theorem coordinate_realize (i : Fin 3) (p : Poly) :
    coordinate i (realize p) = realize (pderiv i p) := by
  funext x
  exact (coordinate_derivative i p x).deriv

theorem gradient_realize (p : Poly) (x : Point) :
    gradient (realize p) x = grad p x := by
  funext i
  exact congrFun (coordinate_realize i p) x

theorem laplacian_realize (p : Poly) : laplacian (realize p) = realize (lap p) := by
  funext x
  simp only [laplacian, coordinate_realize, Pi.add_apply, lap]
  simp only [realize, map_add]

theorem ordinary (v : MvPolynomial (Fin 3) ℝ) :
    (v.IsHomogeneous 6 ∧ ∀ x : Fin 3 → ℝ,
      ¬LinearIndependent ℝ
        ![gradient (realize v) x,
          gradient (laplacian (realize v)) x,
          gradient (laplacian (laplacian (realize v))) x]) ↔
    ∃ (p : Form 4) (z : Input), v = sextic p z := by
  simp only [laplacian_realize, gradient_realize]
  exact classification v

end Heat
