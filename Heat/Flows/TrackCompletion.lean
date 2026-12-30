module

public import Heat.Flows.TrackConsistency

@[expose] public section

noncomputable section
namespace Heat.Flows
open Filter Set


namespace Spectral
open Polynomial Module


namespace Field
open Bivariate Heat.Helmholtz.Fiber.Order
open scoped Topology
variable {p q v : Labels}


namespace Connection


namespace Jet
variable {R : Type} [CommRing R]
variable {u w : Track p} {r s : GermRow p} {z : Four (Track p)} {T S : GermTable p}

lemma diagonal {a b c k : Polynomial R} (hk : k * (b^2-a*c) = 1) {x y : Stream R}
    (hx : operate b x = operate a y) (hy : operate c x = operate b y) : x = 0 := by
  have h : operate (b^2) x = operate (a*c) x := by
    rw [pow_two,op_mul,hx,← op_mul,mul_comm b,op_mul,op_mul,hy]
  have he : operate (b^2-a*c) x = 0 := by
    rw [operate,map_sub,LinearMap.sub_apply,sub_eq_zero]
    exact h
  have hm := congrArg (fun r => operate r x) hk
  rw [op_mul,he,map_zero,operate,map_one] at hm
  exact hm.symm

lemma complete {H : Second (Poly p)} {k : Poly p} (hk : k * H.det = 1)
    (h : Fits e₁ (H.horizontal act k) z) (g : Fits e₂ (H.vertical act k) z) :
    Fills e₁ (H.horizontal act k) z ∧ Fills e₂ (H.vertical act k) z := by
  let u := changeBy e₁ (H.horizontal act k) z 3
  let w := changeBy e₂ (H.vertical act k) z 3
  have hu : operate (H.xy 3) u = operate (H.xx 3) w :=
    h.mixed g (i := 1) (by decide) (H.flat k hk _ (by decide))
  have hw : operate (H.yy 3) u = operate (H.xy 3) w :=
    h.mixed g (i := 2) (by decide) (H.flat k hk _ (by decide))
  have he : k * ((H.xy 3)^2 - H.xx 3 * H.yy 3) = 1 := by
    unfold Second.det Second.a Second.b Second.c at hk
    convert hk using 1
    ring
  constructor
  · intro i
    by_cases hi : i = 3
    · subst i
      exact sub_eq_zero.mp (diagonal he hu hw)
    exact h i hi
  intro i
  by_cases hi : i = 3
  · subst i
    rw [mul_comm (H.xx 3)] at he
    exact sub_eq_zero.mp (diagonal he hw.symm hu.symm)
  exact g i hi

end Jet

end Connection
end Field
end Spectral
end Heat.Flows
