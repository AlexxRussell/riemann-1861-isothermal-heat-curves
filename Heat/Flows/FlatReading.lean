module

public import Heat.Flows.FlatResultant
public import Heat.Flows.FlatInfinite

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


def half (g : germs p) := scalar p (1/2)*g

lemma double_half (g : germs p) : 2*half g = g := by
  have h : 2*scalar p (1/2) = 1 := by
    apply Subtype.ext
    exact Germ.coe_eq.mpr (show (fun _ : Labels => (2:ℝ)*(1/2)) =ᶠ[𝓝 p] fun _ => 1 from
      Eventually.of_forall fun _ => by norm_num)
  rw [half,← mul_assoc,h,one_mul]

def equations (D L : Coeff p) : TwoSheet.Rows p :=
  ⟨⟨L.a,half L.b,D.a,half D.b,L.c,L.d,1⟩,D.c,D.d,0⟩

lemma equations_pair (h : D.transverse f = 0) (he : g = L.op f) :
    TwoSheet.Pair (equations D L) f g := by
  constructor
  · simp only [equations,double_half,one_mul]
    exact he.symm
  simp only [equations,double_half,zero_mul]
  rw [Coeff.transverse,Coeff.op] at h
  linear_combination h

lemma equations_resultant (D L : Coeff p) :
    (equations D L).res = D.resultant L.a L.b := by
  simp only [equations,Heat.Helmholtz.Fiber.Order.System.res,Coeff.resultant]
  calc
    _ = L.a^2 - L.a*(2*half L.b)*(2*half D.b)+(2*half L.b)^2*D.a := by ring
    _ = _ := by rw [double_half,double_half]

lemma resultant_eval (h : IsUnit (D.resultant L.a L.b)) :
    evaluate p (equations D L).res ≠ 0 := by
  rw [equations_resultant]
  exact (h.map (evaluate p)).ne_zero

lemma last_nonzero (hq : IsUnit (D.resultant L.a L.b)) :
    (evaluate p L.b)^2 + (evaluate p L.a)^2 ≠ 0 := by
  intro h
  have h₁ : evaluate p L.b = 0 := by nlinarith [sq_nonneg (evaluate p L.a)]
  have h₂ : evaluate p L.a = 0 := by nlinarith
  have he := (hq.map (evaluate p)).ne_zero
  simp [Coeff.resultant,h₁,h₂] at he

end Flat
end Reduced
end Heat.Flows
