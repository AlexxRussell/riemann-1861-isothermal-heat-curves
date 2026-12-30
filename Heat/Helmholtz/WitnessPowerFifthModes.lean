module

public import Heat.Helmholtz.WitnessPowerThirdClass

@[expose] public section

/-! A four-parameter family of quintic graphs of spectrum 1, 16, 25. -/

noncomputable section
namespace Heat.Helmholtz.Witness
open Flows Real Matrix Set Filter
open scoped Topology ContDiff

namespace Power

namespace Fifth

variable (a : Coeff)

def r (p : Point) := p 1^2 - 2*p 0
def H (p : Point) := 105 / 2 * p 2^2 + a.β*p 2 + a.α
def G (p : Point) := 245 / 4 * p 2^4 + 7*a.β / 3 * p 2^3 + (7*a.α-15)*p 2^2 + a.γ*p 2 + a.δ
def Hz (p : Point) := 105*p 2 + a.β
def Gz (p : Point) := 245*p 2^3 + 7*a.β*p 2^2 + 2*(7*a.α-15)*p 2 + a.γ

def F (p : Point) := 15*p 0^2 - 15*p 0*p 1^2 + 5/4 * p 1^4 + H a p * r p + G a p
def P (p : Point) := 30*p 0 - 15*p 1^2 - 2*H a p
def Q (p : Point) := -(30*p 0*p 1) + 5*p 1^3 + 2*H a p*p 1
def T (p : Point) := Hz a p * r p + Gz a p

lemma literal (p : Point) : F a p =
    -10*(r p*p 0+p 0^2) + 5/4*r p^2 + H a p * r p + G a p := by
  unfold F r
  ring

lemma deriv : Partials (F a) (P a) (Q a) (T a) := by
  unfold F P Q T H G Hz Gz r
  constructor <;> funext p <;> apply coordinate_of_deriv <;>
    simp [Function.update] <;> compute_derivative

lemma profile : Profile 4 (F a) (P a) (Q a) (T a) := by
  refine ⟨by decide,by unfold F H G r;fun_prop,deriv a,fun p => ?_,fun p => ?_⟩
  · have h := (deriv a).trace (x:=p) (r:=30) (s:=-(30*p 0) + 15*p 1^2 + 2*H a p)
      (t:=105*r p + 14*H a p-30)
      (by apply coordinate_of_deriv; simp [Function.update,P,H]; compute_derivative)
      (by apply coordinate_of_deriv; simp [Function.update,Q,H]; compute_derivative)
      (by apply coordinate_of_deriv; simp [Function.update,T,r,Hz,Gz,H]; compute_derivative)
    norm_num [h,P,r]
    ring
  norm_num [P,Q]
  ring

end Fifth

end Power

end Heat.Helmholtz.Witness
