module

public import Heat.Flows.SharpKilling
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Sharp
open Quadratic FiniteHeat

variable {a b c : ℝ} {x p d w : Point} {B : Set Point} {I : Set ℝ}
    {f g : Scalar} {E : Point → Point → Prop} {s : ℝ}


/-- Taylor evaluation along the line from p to x. The six probes
use only derivatives at p, even for endpoints outside the domain. -/
def line (p x : Point) (r : ℝ) := p + r • (x-p)

def taylor (p x : Point) (f : Scalar) :=
  let h := f ∘ line p x
  h 0 + deriv h 0 + deriv (deriv h) 0 / 2 + deriv (deriv (deriv h)) 0 / 6

def degreeThree (p x : Point) (f : Scalar) : Prop :=
  ∃ d e h k : ℝ, ∀ t, f (line p x t) = d + e*t + h*t^2 + k*t^3

lemma degreeThree.value (h : degreeThree p x f) : taylor p x f = f x := by
  obtain ⟨d,e,u,k,he⟩ := h
  have hv : f ∘ line p x = fun t => d + e*t + u*t^2 + k*t^3 := funext he
  have h₁ : deriv (f ∘ line p x) = fun t => e + 2*u*t + 3*k*t^2 := by
    rw [hv];funext t;apply HasDerivAt.deriv;compute_derivative
  have h₂ : deriv (deriv (f ∘ line p x)) = fun t => 2*u+6*k*t := by
    rw [h₁];funext t;apply HasDerivAt.deriv;compute_derivative
  have h₃ : deriv (deriv (deriv (f ∘ line p x))) = fun _ => 6*k := by
    rw [h₂];funext t;apply HasDerivAt.deriv;compute_derivative
  have hh := he 1
  simp [line] at hh
  unfold taylor
  dsimp only
  rw [h₃,h₂,h₁,hv,hh]
  ring

lemma degreeThree.add (hf : degreeThree p x f) (hg : degreeThree p x g) :
    degreeThree p x (fun y => f y + g y) := by
  obtain ⟨d,e,h,k,hf⟩ := hf
  obtain ⟨l,m,n,r,hg⟩ := hg
  refine ⟨d+l,e+m,h+n,k+r,fun t => ?_⟩
  simp only [hf,hg]
  ring

lemma degreeThree.scale (hf : degreeThree p x f) (c : ℝ) :
    degreeThree p x (fun y => c*f y) := by
  obtain ⟨d,e,h,k,hf⟩ := hf
  refine ⟨c*d,c*e,c*h,c*k,fun t => ?_⟩
  simp only [hf]
  ring

lemma degreeThree.term (d e : ℝ) (he : ∀ r, f (line p x r) = d + r*e)
    (c : ℝ) (i j : Fin 3) : degreeThree p x (fun y => c*y i*y j*f y) := by
  let s := x i - p i
  let t := x j - p j
  refine ⟨c*p i*p j*d,c*((s*p j+p i*t)*d+p i*p j*e),c*(s*t*d+(s*p j+p i*t)*e),
    c*s*t*e,fun r => ?_⟩
  simp only [he]
  simp only [line,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,s,t]
  ring

end Sharp
end Heat.Flows
