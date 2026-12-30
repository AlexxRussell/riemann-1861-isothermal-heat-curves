module

public import Heat.Flows.FlatDifferentiate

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


structure Split (D L : Coeff p) (R : Residual p) (a b : germs p) : Prop where
  r : R.r = a*(first D L).r + b*(second D L).r
  s : R.s = a*(first D L).s + b*(second D L).s

lemma split_top (hq : IsUnit (D.resultant L.a L.b)) (R : Residual p) :
    ∃ a b, Split D L R a b := by
  obtain ⟨q,hq⟩ := hq
  let w := (↑q⁻¹ : germs p)
  have hw : w * D.resultant L.a L.b = 1 := Units.inv_mul_of_eq hq
  refine ⟨w * ((L.a-L.b*D.b)*R.r + L.b*D.a*R.s),w * (-L.b*R.r + L.a*R.s),?_,?_⟩
  · simp only [first,second,Xlaw,Ylaw,Raw.normalize]
    calc
      R.r = w * D.resultant L.a L.b * R.r := by rw [hw,one_mul]
      _ = _ := by unfold Coeff.resultant; ring
  · simp only [first,second,Xlaw,Ylaw,Raw.normalize]
    calc
      R.s = w * D.resultant L.a L.b * R.s := by rw [hw,one_mul]
      _ = _ := by unfold Coeff.resultant; ring

variable {R : Residual p} {a b : germs p}

def rest (D L : Coeff p) (R : Residual p) (a b : germs p) (f : Residual p → germs p) :=
  f R - a*f (first D L) - b*f (second D L)

def Test (S : System p) (t : ℝ) (a b m n u v : germs p) : Prop :=
  a • scalar p t • basis p 1 + b • scalar p t • basis p 2 +
    m • S.dx (S.dx (basis p 0)) + n • S.dx (S.dy (basis p 0)) +
    u • basis p 1 + v • basis p 2 = 0

lemma Split.test {S : System p} {t : ℝ} (h : Split D L R a b) (hn : S.Normal D L t)
    (hr : S.residual R (basis p 0) = 0) :
    Test S t a b (rest D L R a b Residual.m) (rest D L R a b Residual.n)
      (rest D L R a b Residual.u) (rest D L R a b Residual.v) := by
  have he := hn.first
  have hk := hn.second
  simp only [System.residual,h.r,h.s] at hr
  simp only [System.residual] at he hk
  unfold Test rest
  rw [← hn.x,← hn.y] at *
  linear_combination (norm := module) hr - a • he - b • hk

end Flat
end Reduced
end Heat.Flows
