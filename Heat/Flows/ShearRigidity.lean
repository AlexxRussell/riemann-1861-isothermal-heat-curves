module

public import Heat.Flows.ShearRates

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Moving
variable {K : Type*} [Field K]
open Speed


variable {S : Frame K}

namespace Shear
variable [CharZero K]

namespace Cubic

variable {δ : Derivation ℤ K K}
  {n m b d w x y z p q r s : K}

/-- Differential data for three cubic entries satisfying W²=NP. -/
structure Rates (δ : Derivation ℤ K K) (n w c u v : K) : Prop where
  value : w = c*n
  varying : δ c ≠ 0
  left : δ u = -u^2
  right : δ v = -v^2
  first : δ n = n*(2*u+v)
  third : δ (δ (δ n)) = 6*n*u^2*v
  derivative : δ (n*δ c) = n*δ c*v
  mixed : δ (δ w)-c*δ (δ n) = 2*(n*δ c)*(u+v)

omit [CharZero K] in
lemma reduce_rates {c u v : K} (N : Jet δ n m b d) (W : Jet δ w x y z)
    (hw : w = c*n) (hn : n ≠ 0) (hc : δ c ≠ 0)
    (h : Split n m b d (x-c*m) (y-c*b) (z-c*d) u v) : Rates δ n w c u v := by
  have ht := slope N W hw
  have hx : x-c*m ≠ 0 := ht ▸ mul_ne_zero hn hc
  obtain ⟨ha,hb,he⟩ := rates N W hw hn hx h
  refine ⟨hw,hc,ha,hb,N.one.trans h.first,?_,by rw [ht,he],?_⟩
  · rw [N.one,N.two,Derivation.leibniz,d_two,smul_zero,add_zero,smul_eq_mul,N.three,h.third]
    ring
  rw [W.one,W.two,N.one,N.two,ht]
  linear_combination 2*h.axis

theorem dichotomy (N : Cubic δ n) (W : Cubic δ w) (P : Cubic δ p)
    (hn : n ≠ 0) (he : w^2 = n*p) :
    (∃ c, δ c = 0 ∧ w = c*n) ∨ ∃ c u v, Rates δ n w c u v := by
  let c := w/n
  have hw : w = c*n := (div_mul_cancel₀ _ hn).symm
  by_cases hc : δ c = 0
  · exact Or.inl ⟨c,hc,hw⟩
  obtain ⟨m,b,d,hN⟩ := jet N
  obtain ⟨x,y,z,hW⟩ := jet W
  obtain ⟨q,r,s,hP⟩ := jet P
  have hx : x-c*m ≠ 0 := (slope hN hW hw) ▸ mul_ne_zero hn hc
  obtain ⟨_,_,hr⟩ := (compare hN hW hP he).reduce hn hw
  obtain ⟨u,v,hv⟩ := hr.split hn hx
  exact Or.inr ⟨c,u,v,reduce_rates hN hW hw hn hc hv⟩

end Cubic

end Shear
end Moving
end Heat.Flows
