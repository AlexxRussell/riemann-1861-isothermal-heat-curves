module

public import Heat.Flows.SharpIndefinite

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Sharp
open Quadratic FiniteHeat

variable {a b c : ℝ} {x p d w : Point} {B : Set Point} {I : Set ℝ}
    {f g : Scalar} {E : Point → Point → Prop} {s : ℝ}


def alpha := (-1 + √3) / 2
def beta := (-1 - √3) / 2

def w₁ (p : Point) := X (-2) 1 p + alpha*Y 1 p
def w₂ (p : Point) := X (-2) 1 p + beta*Y 1 p

def W₆ (v : Coeff 6) (p : Point) :=
  v 0 + v 1*w₁ p + v 2*w₂ p + v 3*w₁ p^2 + v 4*w₂ p^2 + v 5*(w₁ p^3-w₂ p^3)

def changeBasis : Coeff 6 →ₗ[ℝ] Coeff 6 where
  toFun v := ![-2*(v 1+v 2),alpha*v 1+beta*v 2,v 0,4*(v 3+v 4),
    -2*(alpha*v 3+beta*v 4),8*√3/3*v 5]
  map_add' := by intro u v;funext i;fin_cases i <;> simp <;> ring
  map_smul' := by intro t v;funext i;fin_cases i <;> simp <;> ring

lemma basis_bijective : Function.Bijective changeBasis := by
  have hs : 0 < √3 := by positivity
  have h (x y : ℝ) (h₁ : x+y = 0) (h₂ : alpha*x+beta*y=0) : x = 0 ∧ y = 0 := by
    have ha : √3 * x = 0 := by
      unfold alpha beta at h₂
      linear_combination h₂ + (1+√3)/2*h₁
    have hx := (mul_eq_zero.mp ha).resolve_left hs.ne'
    exact ⟨hx,by linarith⟩
  have hi : Function.Injective changeBasis := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    have he (i : Fin 6) := congrFun hv i
    have h₀ := he 0
    have h₁ := he 1
    have h₂ := he 2
    have h₃ := he 3
    have h₄ := he 4
    have h₅ := he 5
    simp [changeBasis,hs.ne'] at h₀ h₁ h₂ h₃ h₄ h₅
    obtain ⟨ha,hb⟩ := h _ _ h₀ h₁
    obtain ⟨hc,hd⟩ := h _ _ h₃ h₄
    funext i
    fin_cases i <;> simp [ha,hb,hc,hd,h₂,h₅]
  exact ⟨hi,(LinearMap.injective_iff_surjective (f := changeBasis)).mp hi⟩

end Sharp
end Heat.Flows
