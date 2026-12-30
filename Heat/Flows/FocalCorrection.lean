module

public import Heat.Flows.FocalSplit

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Focal
variable {K : Type*} [Field K]
open Speed

variable {P : Base K} {t u v x y z a b c k : K}

variable {w m n g e : K}

namespace Roots
variable (h : Roots P a b)
include h

set_option maxHeartbeats 640000 in
lemma correction {j : K} (hj : P.R j = P.D b-P.D a)
    (hx : P.R x = -2*a*x) (hy : P.R y = -2*b*y) :
    P.normal (a+b) (a*b) (j*(x-y)) =
      -(3*(a+b)*P.D (a+b)+2*P.R (P.D (a+b)))*(x+y)-P.D (a+b)*P.R (x+y) := by
  simp only [Base.normal,map_sub,map_add,Derivation.leibniz,map_neg,smul_eq_mul,
    hx,hy,hj,h.ra,h.rb,h.da,h.swap.da,d_two]
  ring

lemma corrected (hv : Variation P (a+b) (a*b) c w) (hz : P.R z = w*z)
    {j : K} (hj : P.R j = P.D b-P.D a)
    (hs : z = x+y) (hx : P.R x = -2*a*x) (hy : P.R y = -2*b*y) :
    P.normal (a+b) (a*b) (c*z-j*(x-y)) = 0 := by
  have he := hv.transport hz
  rw [hs] at he
  have hc := he.trans (h.correction hj hx hy).symm
  rw [hs]
  unfold Base.normal at hc ⊢
  rw [map_sub,map_sub]
  linear_combination hc

end Roots

end Focal
end Heat.Flows
