module

public import Heat.Flows.FocalLaplace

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

variable {q l : K} {L : K → K}

namespace Base

/-- Differential equations for speed and transverse Laplacian under
normal translation, together with the normal-fibre bracket. -/
structure Parallel (P : Base K) (g e q c z l : K) : Prop where
  bracket : ∀ f, P.R (P.T f) - P.T (P.R f) = l*P.T f
  te : P.T e = 0
  speed : P.normal g e z = 0
  trace : P.normal g e (q+c*z) =
    -(3*g*P.D g+2*P.R (P.D g))*z-P.D g*P.R z

namespace Parallel
variable (h : P.Parallel g e q c z l) (r : P.Laplace g q c z L)
include h r

lemma riccati (hw : P.T (P.R z) = w*P.T z) : P.R w = -w^2-3*g*w-6*e := by
  have hv := h.bracket z
  have hk := h.bracket (P.R z)
  have hd := congrArg P.T h.speed
  simp only [normal,map_add,Derivation.leibniz,smul_eq_mul,r.tg,h.te,map_zero,
    show P.T 3 = 0 by simpa using P.T.map_natCast 3,
    show P.T 6 = 0 by simpa using P.T.map_natCast 6,hw] at hd
  rw [hw] at hv hk
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul] at hk
  apply mul_right_cancel₀ r.varying
  linear_combination hk + hd - w*hv

omit r in
lemma linear :
    P.normal g e q + (2*P.R c + P.D g)*P.R z +
      (P.R (P.R c)+3*g*P.R c+3*g*P.D g+2*P.R (P.D g))*z = 0 := by
  have he := h.trace
  have hs := h.speed
  simp only [normal,map_add,Derivation.leibniz,smul_eq_mul] at he hs ⊢
  linear_combination he - c*hs

lemma law (hw : P.T (P.R z) = w*P.T z) :
    (2*P.R c+P.D g)*w + P.R (P.R c)+3*g*P.R c+3*g*P.D g+2*P.R (P.D g) = 0 := by
  have hc := P.preserveR _ r.tc
  have hg := P.preserveD _ r.tg
  have hq := P.preserveR _ r.tq
  have he := congrArg P.T h.linear
  simp only [normal,map_add,Derivation.leibniz,smul_eq_mul,map_zero,hw,h.te,r.tg,r.tq,
    hc,hg,hq,P.preserveR _ hc,P.preserveR _ hg,P.preserveR _ hq,d_two,
    show P.T 3 = 0 by simpa using P.T.map_natCast 3,
    show P.T 6 = 0 by simpa using P.T.map_natCast 6] at he
  apply mul_right_cancel₀ r.varying
  linear_combination he

theorem variation : Variation P g e c (P.T (P.R z) / P.T z) := by
  have hw := (div_mul_cancel₀ (P.T (P.R z)) r.varying).symm
  exact ⟨r.tc,h.riccati r hw,h.law r hw⟩

end Parallel
end Base

end Focal
end Heat.Flows
