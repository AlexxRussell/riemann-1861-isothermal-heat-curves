module

public import Heat.Flows.SheetSection

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace TwoSheet
open Heat.Helmholtz.Fiber.Order Heat.Flows.Bivariate

variable {p : Labels} {f g : germs p}

open FiniteHeat Thermal Heat.Helmholtz Heat.Helmholtz.Fiber
variable {B : Set Point} {a b : Scalar} {E : Point → Point → Prop} {x y : Point} {ho : IsOpen B}

namespace Branch

variable {D : Frame B E a b} (L : Branch D p)

lemma positive (h : regular a b x) : 0 < gram a b x 2 :=
  pos_of_mul_pos_right (by linarith [gram_det h,sq_nonneg (gram a b x 1)] :
    0 < gram a b x 0 * gram a b x 2) (gram_pos h).le

lemma gramAnalytic (i : Fin 3) :
    AnalyticAt ℝ (fun q => gram a b (L.lift q) i) p :=
  (anaCoord (anaGram (D.left _ L.mem) (D.right _ L.mem)) i).comp L.ana

lemma weight : AnalyticAt ℝ (fun q => (gram a b (L.lift q) 2)⁻¹) p :=
  (L.gramAnalytic 2).inv (positive L.reg).ne'

def row : Row p :=
  ⟨Bivariate.atPoint ((L.gramAnalytic 0).mul L.weight),
    Bivariate.atPoint ((L.gramAnalytic 1).mul L.weight),
    Bivariate.atPoint (((anaLap (D.left _ L.mem)).comp L.ana).mul L.weight),
    Bivariate.atPoint (((anaLap (D.right _ L.mem)).comp L.ana).mul L.weight),
    Bivariate.atPoint L.weight⟩

lemma elliptic : L.row.elliptic := by
  change (gram a b (L.lift p) 1 * (gram a b (L.lift p) 2)⁻¹)^2 <
    gram a b (L.lift p) 0 * (gram a b (L.lift p) 2)⁻¹
  have h := positive L.reg
  field_simp
  linarith [gram_det L.reg]

lemma different (M : Branch D p)
    (h : ¬ ∃ r : ℝ, gram a b (L.lift p) = r • gram a b (M.lift p)) :
    L.row.different M.row := by
  by_contra hh
  unfold Row.different at hh
  push Not at hh
  change gram a b (L.lift p) 0 * (gram a b (L.lift p) 2)⁻¹ =
      gram a b (M.lift p) 0 * (gram a b (M.lift p) 2)⁻¹ ∧
    gram a b (L.lift p) 1 * (gram a b (L.lift p) 2)⁻¹ =
      gram a b (M.lift p) 1 * (gram a b (M.lift p) 2)⁻¹ at hh
  have hl := positive L.reg
  have hm := positive M.reg
  apply h
  refine ⟨gram a b (L.lift p) 2 / gram a b (M.lift p) 2,?_⟩
  funext i
  simp only [Pi.smul_apply,smul_eq_mul]
  obtain ⟨h₁,h₂⟩ := hh
  fin_cases i
  · change gram a b (L.lift p) 0 = _ * gram a b (M.lift p) 0
    field_simp at h₁ ⊢
    linarith
  · change gram a b (L.lift p) 1 = _ * gram a b (M.lift p) 1
    field_simp at h₂ ⊢
    linarith
  change gram a b (L.lift p) 2 = _ * gram a b (M.lift p) 2
  field_simp

end Branch
end TwoSheet
end Heat.Flows
