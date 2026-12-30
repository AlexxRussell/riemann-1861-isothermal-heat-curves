module

public import Heat.Flows.TranslationODEStationary

@[expose] public section

noncomputable section
namespace Heat.Flows

namespace TranslationODE
open Speed
variable {K : Type*} [Field K] [CharZero K]
    {D : Derivation ℤ K K} {x y z w a b c d e f g k l m p q u v t h : K}

variable {j : K} {R : Derivation ℤ K K}

/-- A heat snapshot whose Laplacian is independent of it rules out
the stationary branch. The two remaining cases distinguish the
conformal family from the logarithmic and angular family. -/
theorem Row.exact_cases (hf : Row D R j c u w f) (hg : Row D R j c u w g)
    (he : g = evolve D R j c u w f)
    (hs : R f*D g - R g*D f ≠ 0)
    (h : Balance D c u) (hc : D c = 0) (hw : w = u*D (D u)+(D u-c)^2)
    (hj : D j = 2*j) (hn : j ≠ 0) (hr : R u = 0) (hk : R (D (R f)) = D (R (R f))) :
    c ≠ 0 ∧ ((D u = c ∧ w = 0) ∨ (D u = 0 ∧ u = -c ∧ w = c^2)) := by
  rcases hf.alternatives hg hs h hc hj hn with hu|⟨hu,hv,hn'⟩
  · have hw' : w = 0 := by simp [hw,hu,hc]
    refine ⟨?_,Or.inl ⟨hu,hw'⟩⟩
    rintro rfl
    subst w g
    obtain ⟨h₁,h₂⟩ := hf.stationary hu hn hj hr hk
    exact hs (by rw [h₁,h₂,mul_zero,zero_mul,sub_zero])
  exact ⟨hn',Or.inr ⟨hu,hv,by simp [hw,hu]⟩⟩

end TranslationODE
end Heat.Flows
