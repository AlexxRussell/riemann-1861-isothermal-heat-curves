module

public import Heat.Flows.BivariateHessian
public import Heat.Flows.LineChart
public import Heat.Flows.DiagonalHeat
public import Heat.Flows.FiniteCriterion

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Six
open Bivariate Thermal FiniteHeat
open scoped ContDiff

variable {p : Labels} {F : Labels → ℝ}

def c (p : Labels) : ℝ →+* germs p where
  toFun := scalar p
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] lemma diff_c (v : Labels) (a : ℝ) : diff v (c p a) = 0 := diff_scalar v a

lemma cancel {f : germs p} {r : ℝ} (hr : r ≠ 0) (h : c p r * f = 0) : f = 0 :=
  scalar_cancel hr h

lemma faithful : Function.Injective (c p) := by
  intro a b he
  have hh : (fun _ : Labels => a) =ᶠ[𝓝 p] (fun _ => b) := Germ.coe_eq.mp (congrArg Subtype.val he)
  exact hh.self_of_nhds

/-- Constant transverse symbol, affine diagonal variation in the basic
operator, and constant drift. Both diagonal and shifted pencils fit here. -/
structure Pencil where
  A : ℝ
  B : ℝ
  C : ℝ
  r : ℝ
  s : ℝ
  t : ℝ
  u : ℝ
  v : ℝ

namespace Pencil
variable (m : Pencil)

def transverse (f : germs p) :=
  c p m.A * X (X f) + 2 * c p m.B * X (Y f) + c p m.C * Y (Y f)

def mixed (f : germs p) :=
  (c p m.A+c p m.B) * X (X (Y f)) + (c p m.B+c p m.C) * X (Y (Y f))

def evolution (f : germs p) :=
  (4*label p 0+c p m.r)*X (X f) + 2*c p m.s*X (Y f) +
    (4*label p 1+c p m.t)*Y (Y f) + c p m.u*X f + c p m.v*Y f

def allowed (f : germs p) := m.transverse f = 0 ∧ m.mixed f = 0

/-- The determinant left over after eliminating the pure fourth
partials is the Gram determinant times the symbol at (1,1). -/
def regular : Prop :=
  m.A ≠ 0 ∧ m.C ≠ 0 ∧ (m.A*m.C-m.B^2)*(m.A+2*m.B+m.C) ≠ 0

lemma evolution_X (f : germs p) :
    X (m.evolution f) = m.evolution (X f) + 4*X (X f) := by
  simp only [evolution,X,Y,diff_add,diff_mul,diff_four,diff_c,diff_two,comm e₂ e₁,
    X_left,X_right,zero_mul,mul_zero,add_zero,zero_add,mul_one]
  ring

lemma evolution_Y (f : germs p) :
    Y (m.evolution f) = m.evolution (Y f) + 4*Y (Y f) := by
  simp only [evolution,X,Y,diff_add,diff_mul,diff_four,diff_c,diff_two,comm e₂ e₁,
    Y_left,Y_right,zero_mul,mul_zero,add_zero,zero_add,mul_one]
  ring

end Pencil
end Six
end Heat.Flows
