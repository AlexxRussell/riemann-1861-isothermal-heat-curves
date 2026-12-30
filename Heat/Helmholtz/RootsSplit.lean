module

public import Heat.Helmholtz.RootsRows

@[expose] public section

/-! The two characteristic cubics are harmonic on their respective planes. The traced equations couple them through a single scalar each. -/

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

def left (X : Model p) (z : ℂ) : ℂ := ↑(coeff X.U 1 0) + 2*z*↑(coeff X.V 1 0)
def right (X : Model p) (z : ℂ) : ℂ := ↑(coeff X.U 0 1) + 2*z*↑(coeff X.V 0 1)

lemma Root.radical (hz : Root X z) (h : Kernel X R S) :
    rad (poly R S z) (normal X z) := by
  intro i j
  have hh := congrArg Complex.ofReal (square_row h i j)
  have hk := congrArg Complex.ofReal (mixed_row h i j)
  simp only [Complex.ofReal_sub,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_zero,
    Complex.ofReal_ofNat] at hh hk
  change arm (vec (axisA X)) (vec (axisB X)) z ⬝ᵥ (vec (R i j)+z • vec (S i j)) = 0
  simp only [arm,add_dotProduct,dotProduct_add,dotProduct_smul,smul_dotProduct,smul_eq_mul,
    vec_dot]
  unfold Root at hz
  linear_combination hh+z*hk+↑(axisB X ⬝ᵥ S i j)*hz

lemma Root.traced (hz : Root X z) (h : Kernel X R S) (hs : System M X) (i : Fin 3) :
    contract (pencil (formA X) (formB X) z) (poly R S z) i =
      left X z * ↑(part S (axisA X) (axisB X) i) +
      right X z * ↑(part S (axisB X) (axisB X) i) := by
  have hh := congrArg Complex.ofReal (square_trace h hs i)
  have hk := congrArg Complex.ofReal (mixed_trace h hs i)
  simp only [Complex.ofReal_sub,Complex.ofReal_add,Complex.ofReal_mul,
    Complex.ofReal_ofNat] at hh hk
  rw [poly_contract,left,right]
  unfold Root at hz
  linear_combination hh + z*hk + ↑(contract (formB X) S i)*hz

lemma Root.rad_part (hz : Root X z) (h : Kernel X R S) (i : Fin 3) :
    ↑(part R (axisA X) (axisB X) i) + z*↑(part S (axisA X) (axisB X) i) +
    z * part (poly R S z) (vec (axisB X)) (vec (axisB X)) i = 0 := by
  have hr := hz.radical h
  have hh : part (poly R S z) (vec (axisB X)) (normal X z) i = 0 := by
    change vec (axisB X) ⬝ᵥ (fun j => poly R S z i j ⬝ᵥ normal X z) = 0
    unfold rad at hr
    simp only [dotProduct_comm _ (normal X z),hr]
    exact dotProduct_zero _
  rw [Singular.part_symm (harmonic h.first h.last z),normal,arm] at hh
  have hex (L : Ten3 ℂ) (A B : Vec3 ℂ) :
      part L (A+z • B) B i = part L A B i + z*part L B B i := by
    simp only [part,bil,add_dotProduct,smul_dotProduct,smul_eq_mul]
  rw [hex,poly_part R S z (axisA X)] at hh
  exact hh

lemma Root.reduce (hz : Root X z) (h : Kernel X R S) (hs : System M X) (i : Fin 3) :
    (z-opp X z) * contract (pencil (formA X) (formB X) z) (poly R S z) i =
      (right X z-z*left X z) * part (poly R S z) (vec (axisB X)) (vec (axisB X)) i -
      (right X z-opp X z*left X z) *
        part (poly R S (opp X z)) (vec (axisB X)) (vec (axisB X)) i := by
  have ha := hz.rad_part h i
  have hb := hz.other.rad_part h i
  rw [hz.traced h hs]
  simp only [poly_part,Pi.add_apply,Pi.smul_apply,smul_eq_mul,vec] at ha hb ⊢
  linear_combination left X z*ha - left X z*hb

end Heat.Helmholtz.Roots
