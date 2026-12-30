module

public import Heat.Flows.FlatObserve

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Reduced
open Heat.Helmholtz.Fiber.Order Bivariate

variable {p : Labels} {f g : germs p}


namespace Flat
variable {D L : Coeff p}

open FiniteHeat Heat.Helmholtz
variable {B U : Set Point} {a b : Scalar} {x : Point} {E : Point → Point → Prop} {I : Set ℝ}
    {A H : Labels → Point} {W V : Labels → Labels} {F G : Labels → ℝ} {ho : IsOpen B}

variable {t : ℝ} {C : Labels → Array4} {v : State} {d : Point} {M N : Law}


def sample (L : Coeff p) (C : Array4) (v : State) : State :=
  ![v 0,v 1,v 2,evaluate p L.b * toLin C v 1 - evaluate p L.a * toLin C v 2]

lemma sample_read (hf : AnalyticAt ℝ F p) (he : Encodes C F p v) (D L : Coeff p) :
    Fiber.Order.datum (equations D L).toSystem (Bivariate.atPoint hf) = sample L (C p) v := by
  unfold Fiber.Order.datum
  simp only [equations,double_half,map_sub,map_mul,X,Y,value,evaluate_at]
  rw [he.1,he.2.1,he.2.2.1,he.2.2.2.1,he.2.2.2.2]
  rfl

lemma sample_surjective (hq : IsUnit (D.resultant L.a L.b))
    (h₁ : C p 1 3 = evaluate p L.b) (h₂ : C p 2 3 = -evaluate p L.a) :
    Function.Surjective (sample L (C p)) := by
  intro z
  let u : State := ![z 0,z 1,z 2,0]
  let k := (evaluate p L.b)^2 + (evaluate p L.a)^2
  let r := (z 3 - sample L (C p) u 3)/k
  have hn : k ≠ 0 := last_nonzero hq
  have hr : k*r = z 3 - sample L (C p) u 3 := mul_div_cancel₀ _ hn
  refine ⟨![z 0,z 1,z 2,r],?_⟩
  funext i
  fin_cases i
  · rfl
  · rfl
  · rfl
  change evaluate p L.b * toLin (C p) ![z 0,z 1,z 2,r] 1 -
    evaluate p L.a * toLin (C p) ![z 0,z 1,z 2,r] 2 = z 3
  simp only [sample,action,u,k,Matrix.cons_val,h₁,h₂] at hr ⊢
  linear_combination hr

end Flat
end Reduced
end Heat.Flows
