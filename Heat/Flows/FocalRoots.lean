module

public import Heat.Flows.FocalDouble

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Focal
variable {K : Type*} [Field K]
open Speed

variable {P : Base K} {t u v x y z a b c k : K}

/-- The first two symmetric functions of the principal curvatures are
the trace and determinant of a Riccati system. -/
structure Roots (P : Base K) (a b : K) : Prop where
  ne : a ≠ b
  ra : P.R a = -a^2
  rb : P.R b = -b^2
  ta : P.T a = 0
  tb : P.T b = 0

/-- The scalar equations obtained by varying the speed and Laplacian
along the fibre, with w the logarithmic variation of the speed. -/
structure Variation (P : Base K) (g e c w : K) : Prop where
  tc : P.T c = 0
  riccati : P.R w = -w^2-3*g*w-6*e
  law : (2*P.R c + P.D g)*w + P.R (P.R c) + 3*g*P.R c + 3*g*P.D g + 2*P.R (P.D g) = 0

namespace Roots
variable (h : Roots P a b)
include h

lemma swap : Roots P b a := ⟨Ne.symm h.ne,h.rb,h.ra,h.tb,h.ta⟩

lemma da : P.R (P.D a) = -2*a*P.D a := by
  rw [P.comm _ h.ta,h.ra,map_neg,d_sq]
  ring

lemma tg : P.T (a+b) = 0 := by rw [map_add,h.ta,h.tb,zero_add]

variable {w : K} (hv : Variation P (a+b) (a*b) c w)
include hv

lemma degenerate [CharZero K] (hz : 2*P.R c + P.D (a+b) = 0) : P.D a = 0 := by
  have hd := congrArg P.R hz
  simp only [map_add,Derivation.leibniz,d_two,smul_eq_mul,map_zero,h.da,h.swap.da] at hd
  have he := hv.law
  rw [hz,zero_mul] at he
  simp only [map_add,h.da,h.swap.da] at he hz
  have ev : P.D a = P.D b := by
    apply sub_eq_zero.mp
    apply mul_left_cancel₀ (sub_ne_zero.mpr h.ne)
    linear_combination (hd + 3*(a+b)*hz - 2*he)/3
  have h₀ := congrArg P.R ev
  rw [h.da,h.swap.da,← ev] at h₀
  apply mul_left_cancel₀ (sub_ne_zero.mpr h.ne)
  linear_combination -h₀/2

lemma tw [CharZero K] (hn : P.D a ≠ 0) : P.T w = 0 := by
  have h₀ : 2*P.R c+P.D (a+b) ≠ 0 := fun he => hn (h.degenerate hv he)
  have hc := hv.tc
  have ht := congrArg P.T hv.law
  simp only [Derivation.leibniz,smul_eq_mul,map_add,map_zero,d_two,P.preserveR _ hc,
    P.preserveR _ (P.preserveR _ hc),P.preserveD _ h.ta,P.preserveD _ h.tb,
    P.preserveR _ (P.preserveD _ h.ta),P.preserveR _ (P.preserveD _ h.tb),
    show P.T 3 = 0 by simpa using P.T.map_natCast 3,h.ta,h.tb] at ht
  apply mul_left_cancel₀ h₀
  rw [map_add]
  linear_combination ht

end Roots

end Focal
end Heat.Flows
