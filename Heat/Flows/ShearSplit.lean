module

public import Heat.Flows.ShearShift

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

/-- Quadratic times linear, including coincidence of the two roots.
The rates are taken at the current parameter, so zero rates cover
degree drops rather than requiring roots at infinity. -/
structure Split (n m b d x y z u v : K) : Prop where
  first : m = n*(2*u+v)
  second : b = n*(u^2+2*u*v)
  third : d = n*u^2*v
  axis : y = x*(u+v)
  tail : z = x*u*v

omit [CharZero K] in
lemma RankOne.split_aux {u v g : K} (h : RankOne n m b d 0 x y z 0 0 r s)
    (hx : x ≠ 0) (hm : m = n*(2*u+v))
    (hy : y = x*(u+v)) (hz : z = x*g) : Split n m b d x y z u v := by
  have hr : n*r = x^2 := by simpa using h.two.symm
  have hs : n*s = x^2*v := by
    have he := h.three
    rw [hm,hy] at he
    linear_combination -he - (2*u+v)*hr
  have hb : b = n*(2*g+u^2) := by
    have he := h.four
    rw [hm,hy,hz] at he
    apply mul_left_cancel₀ (pow_ne_zero 2 hx)
    linear_combination -n*he - n*(2*u+v)*hs - b*hr
  have hd : d = n*(2*u*g-u^2*v) := by
    have he := h.five
    rw [hy,hz,hb] at he
    apply mul_left_cancel₀ (pow_ne_zero 2 hx)
    linear_combination -n*he - n*(2*g+u^2)*hs - d*hr
  have h₀ : g = u*v := by
    have he := h.six
    rw [hz,hd] at he
    suffices x^2*(g-u*v)^2 = 0 from
      sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp this).resolve_left (pow_ne_zero _ hx)))
    linear_combination he + (2*u*g-u^2*v)*hs
  exact ⟨hm,by rw [hb,h₀];ring,by rw [hd,h₀];ring,hy,by rw [hz,h₀];ring⟩

omit [CharZero K] in
lemma RankOne.split (h : RankOne n m b d 0 x y z 0 0 r s) (hn : n ≠ 0) (hx : x ≠ 0) :
    ∃ u v, Split n m b d x y z u v := by
  refine ⟨m/n-y/x,2*(y/x)-m/n,
    h.split_aux (g := z/x) hx ?_ ?_ (mul_div_cancel₀ _ hx).symm⟩
  · field_simp
    ring
  field_simp
  ring

end Cubic

end Shear
end Moving
end Heat.Flows
