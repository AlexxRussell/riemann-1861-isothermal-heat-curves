module

public import Heat.Flows.FocalQuotient

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Focal
variable {K : Type*} [Field K]
open Speed

variable {P : Base K} {t u v x y z a b c k : K}

variable {w m n g e : K} [CharZero K]

namespace Roots
variable (h : Roots P a b)
include h

theorem first (hv : Variation P (a+b) (a*b) c w) (hc : P.Compatible (a+b) c) :
    P.D a = 0 := by
  by_contra hn
  have ha : a ≠ 0 := fun h₀ => hn (by rw [h₀,map_zero])
  obtain ⟨t,l⟩ := factor h.ra h.ta
  obtain ⟨u,r⟩ := factor h.rb h.tb
  have hr := l.unit ha
  have hg := l.trace r hr h.ne
  have hj := l.tj r hr h.ne
  obtain ⟨hu,hu'⟩ := l.offset r hr h.ne
  obtain ⟨m,n,A,B,he⟩ := h.expand hv hn l r
  apply l.varying hn
  by_cases hm : m = 0
  · by_cases hA : A = 0
    · exact hc.simple_impossible hr l.tt hg (he.minor hj hm hA) (Or.inl (neg_neg _))
    obtain ⟨k,hk,hnz⟩ := he.double hu hu' hj hm hA
    exact hc.double_impossible hr l.tt hg hk hnz
  · exact hc.simple_impossible hr l.tt hg (he.main hu hu' hj hm) (Or.inr rfl)

/-- Both principal curvatures are constant across every regular level. -/
theorem rigidity (hv : Variation P (a+b) (a*b) c w) (hc : P.Compatible (a+b) c) :
    P.D a = 0 ∧ P.D b = 0 := by
  refine ⟨h.first hv hc,h.swap.first (c := c) (w := w) ?_ ?_⟩
  · rw [add_comm b a,mul_comm b a]
    exact hv
  · rw [add_comm b a]
    exact hc

end Roots

end Focal
end Heat.Flows
