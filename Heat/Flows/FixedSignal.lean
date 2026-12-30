module

public import Heat.Flows.FixedTrace

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Fixed
open Snapshot Heat.Helmholtz Quadratic Thermal FiniteHeat

variable {B : Set Point} {I : Set ℝ} {a b : Scalar} {p d : Point} {u : ℝ → Scalar}
    {E : Point → Point → Prop} {t s : ℝ}

lemma annihilator {v : Point} (h : regular a b p) (hv : v ≠ 0) :
    ∃ d, direction a b p d ∧ v ⬝ᵥ d = 0 := by
  by_cases ha : v ⨯₃ gradient a p = 0
  · by_cases hb : v ⨯₃ gradient b p = 0
    · obtain ⟨r,hr⟩ := parallel ha hv
      obtain ⟨s,hs⟩ := parallel hb hv
      exact (h (by rw [hr,hs,map_smul,map_smul,LinearMap.smul_apply,cross_self,
        smul_zero,smul_zero])).elim
    obtain ⟨_,e,_,_,he,hh⟩ := dual_pair hb
    exact ⟨e,Or.inr hh,he⟩
  obtain ⟨_,e,_,_,he,hh⟩ := dual_pair ha
  exact ⟨e,Or.inl hh,he⟩

/-- The projective-direction test uses the actual spatial gradient of
the field, so no global coordinates on a space of leaves are needed. -/
theorem spanning_iff (h : Chart B a b) (hp : p ∈ B) (hu : ClassicalOn B I u)
    (hb : ∀ t ∈ I, basicOnArcs a b B (u t)) :
    Spanning u I p ↔ ∀ d, direction a b p d → ∃ t ∈ I, value u p d t ≠ 0 := by
  constructor
  · intro hs d hd
    obtain ⟨t,ht,s,hs',hr⟩ := spanning_pair hs
    obtain ⟨r,w,h₁⟩ := h.gradient_arc (fun _ hx => (hu.heat t ht _ hx).1) (hb t ht) hp
    obtain ⟨c,v,h₂⟩ := h.gradient_arc (fun _ hx => (hu.heat s hs' _ hx).1) (hb s hs') hp
    specialize h₁ p (mem_arc _ _ hp)
    specialize h₂ p (mem_arc _ _ hp)
    have hn := ((regular_transform h₁ h₂).mp hr).1
    by_contra! hh
    have he := hh t ht
    have hf := hh s hs'
    rw [value,h₁,add_dotProduct,smul_dotProduct,smul_dotProduct,smul_eq_mul,smul_eq_mul] at he
    rw [value,h₂,add_dotProduct,smul_dotProduct,smul_dotProduct,smul_eq_mul,smul_eq_mul] at hf
    rcases hd with ha|hb'
    · apply mul_ne_zero hn ha
      linear_combination v*he - w*hf
    apply mul_ne_zero hn hb'
    linear_combination r*hf - c*he
  intro ht
  obtain ⟨d,_,hd,_,_,_⟩ := dual_pair (h.reg p hp)
  obtain ⟨t,ht',hv⟩ := ht d (Or.inl hd)
  have hv' : gradient (u t) p ≠ 0 := fun he => hv (by rw [value,he,zero_dotProduct])
  obtain ⟨e,he,he'⟩ := annihilator (h.reg p hp) hv'
  obtain ⟨s,hs,hw⟩ := ht e he
  refine (h.spanning_iff hp (fun r hr _ hx => (hu.heat r hr _ hx).1) hb).mpr
    ⟨t,ht',s,hs,fun hn => ?_⟩
  obtain ⟨r,hr⟩ := parallel hn hv'
  exact hw (by rw [value,hr,smul_dotProduct,he',smul_zero])

end Fixed
end Heat.Flows
