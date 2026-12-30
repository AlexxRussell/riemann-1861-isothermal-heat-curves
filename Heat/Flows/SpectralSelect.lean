module

public import Heat.Flows.SpectralPolarize

@[expose] public section

noncomputable section
namespace Heat.Flows
open Filter Set


namespace Spectral
open Polynomial Module

variable {N M : Space} {d a : P} {x y : Vec}


namespace Frame
variable {s : Frame N}

theorem scalar (h : RegularPair N x y)
    (hz : ∀ l, s.Small l → wronskian x y l = 0)
    (hp : ∀ l m, s.Small l → s.Small m → mixed x y l m = 0) : ScalarPair N x y := by
  obtain ⟨l,m,hl,hm,h₀,hd⟩ := s.independent h
  let c := l ((X : P) • x) / l x
  have hlx : l ((X : P) • x) = c * l x := (div_mul_cancel₀ _ h₀).symm
  have hly : l ((X : P) • y) = c * l y := by
    have h' := hz l hl
    rw [wronskian,hlx] at h'
    apply mul_left_cancel₀ h₀
    linear_combination h'
  have hme := eigen hlx hly (hp l m hl hm)
  have hmm : m x * (m ((X : P) • y) - c * m y) - m y * (m ((X : P) • x) - c * m x) = 0 := by
    have h' := hz m hm
    unfold wronskian at h'
    linear_combination h'
  obtain ⟨hmx,hmy⟩ := eliminate hd hme hmm
  have he (k) (hk : s.Small k) :=
    eliminate hd (eigen hlx hly (hp l k hl hk))
      (eigen (sub_eq_zero.mp hmx) (sub_eq_zero.mp hmy) (hp m k hm hk))
  refine ⟨c,s.forced fun k hk => ?_,s.forced fun k hk => ?_⟩
  · rw [map_sub,map_smul k c,smul_eq_mul]
    exact (he k hk).1
  rw [map_sub,map_smul k c,smul_eq_mul]
  exact (he k hk).2

/-- Two elementary functionals suffice to produce a short cyclic realization.
The obstruction is precisely scalar action on the two marked classes. -/
theorem select (hb : s.Budget) (h : RegularPair N x y) (hn : ¬ScalarPair N x y) :
    ∃ d : P, d ≠ 0 ∧ d.natDegree ≤ 6 ∧ ∃ l, Killed N d l ∧ wronskian x y l ≠ 0 := by
  by_contra! bad
  have hz (l) (hl : s.Small l) : wronskian x y l = 0 := by
    obtain ⟨a,ha,he⟩ := hl
    exact bad _ ha.ne (ha.bound hb) _ he
  apply hn (scalar h hz ?_)
  intro l m hl hm
  obtain ⟨d,hd,he,hs⟩ := hl.sum hm hb
  exact polarize _ _ (hz _ hl) (hz _ hm) (bad _ hd he _ hs)

end Frame

end Spectral
end Heat.Flows
