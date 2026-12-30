module

public import Heat.Helmholtz.WitnessPowerFields

@[expose] public section

/-! A four-parameter family of cubic graphs of spectrum 1, 4, 9. -/

noncomputable section
namespace Heat.Helmholtz.Witness
open Flows Real Matrix Set Filter
open scoped Topology ContDiff

namespace Power

namespace Third

variable (a : Coeff)

def P (p : Point) := -(3 + 2*(a.α*p 2+a.β))
def F (p : Point) := (a.α*p 2+a.β)*p 1^2 + P a p*p 0 + a.α*p 2^3 + (3*a.β+6)*p 2^2 + a.γ*p 2 + a.δ
def Q (p : Point) := 2*(a.α*p 2+a.β)*p 1
def T (p : Point) := a.α*p 1^2 - 2*a.α*p 0 + 3*a.α*p 2^2 + 2*(3*a.β+6)*p 2 + a.γ

lemma literal (p : Point) : F a p =
    -3*p 0+(a.α*p 2+a.β)*(p 1^2 - 2*p 0) + (a.α*p 2^3+(3*a.β+6)*p 2^2+a.γ*p 2+a.δ) := by
  unfold F P
  ring

lemma deriv : Partials (F a) (P a) (Q a) (T a) := by
  unfold F Q P T
  constructor <;> funext p <;> apply coordinate_of_deriv <;>
    simp [Function.update] <;> compute_derivative

lemma profile : Profile 2 (F a) (P a) (Q a) (T a) := by
  refine ⟨by decide,by unfold F P;fun_prop,deriv a,fun p => ?_,fun p => ?_⟩
  · have h := (deriv a).trace (x:=p) (r:=0) (s:=2*(a.α*p 2+a.β))
      (t:=6*a.α*p 2 + 2*(3*a.β+6))
      (by apply coordinate_of_deriv; simp [Function.update,P]; compute_derivative)
      (by apply coordinate_of_deriv; simp [Function.update,Q]; compute_derivative)
      (by apply coordinate_of_deriv; simp [Function.update,T]; compute_derivative)
    rw [h,P]
    norm_num
    ring
  norm_num [P,Q]
  ring

end Third

end Power

end Heat.Helmholtz.Witness
