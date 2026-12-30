module

public import Heat.Flows.ReducedRemainder

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Reduced
open Heat.Helmholtz.Fiber.Order Bivariate

variable {p : Labels} {f g : germs p}

variable {D L : Coeff p} {R : Residual p} {J : Ideal (germs p)}

def Coeff.resultant (D : Coeff p) (u v : germs p) := u^2 - u*v*D.b + v^2*D.a

theorem Coeff.coprime {u v : germs p} (he : D.elliptic)
    (hn : evaluate p u ≠ 0 ∨ evaluate p v ≠ 0) :
    evaluate p (D.resultant u v) ≠ 0 := by
  simp only [resultant,map_add,map_sub,map_mul,map_pow]
  unfold elliptic at he
  by_cases h : evaluate p v = 0
  · simpa [h] using pow_ne_zero 2 (hn.resolve_right (not_not.mpr h))
  have hh := mul_pos (sq_pos_of_ne_zero h) (sub_pos.mpr he)
  nlinarith [sq_nonneg (2*evaluate p u - evaluate p v*evaluate p D.b)]

lemma solve_top {K : Type*} [CommRing K] {a b u v x y z : K}
    (hr : IsUnit (u^2-u*v*b+v^2*a)) (hx : u*x+v*y=0)
    (hy : u*y+v*z=0) (hz : a*x+b*y+z=0) : x=0 ∧ y=0 ∧ z=0 := by
  have hx' : x = 0 := hr.mul_left_cancel (by
    linear_combination (u-v*b)*hx - v*hy + v^2*hz)
  have hy' : y = 0 := hr.mul_left_cancel (by
    linear_combination v*a*hx + u*hy - u*v*hz)
  exact ⟨hx',hy',by simpa [hx',hy'] using hz⟩

structure Third (J : Ideal (germs p)) (f : germs p) : Prop extends Jet J f where
  xxx : X (X (X f)) ∈ J
  xxy : X (X (Y f)) ∈ J

lemma Third.fill (hj : Third J f) (hd : D.transverse f = 0) :
    X (Y (Y f)) ∈ J ∧ Y (Y (Y f)) ∈ J := by
  let pr := Ideal.Quotient.mk J
  have hz : ∀ t : germs p, t ∈ J → pr t = 0 := fun _ ht => Ideal.Quotient.eq_zero_iff_mem.mpr ht
  have h₁ := congrArg pr (congrArg (diff e₁) hd)
  have h₂ := congrArg pr (congrArg (diff e₂) hd)
  have hx := hz _ hj.x
  have hy := hz _ hj.y
  have hxx := hz _ hj.xx
  have hxy := hz _ hj.xy
  have hyy := hz _ hj.yy
  have hr := hz _ hj.xxx
  have hs := hz _ hj.xxy
  simp only [X,Y] at hx hy hxx hxy hyy hr hs
  simp only [Coeff.transverse,Coeff.op,X,Y,diff_add,diff_mul,diff_zero,diff_yx,map_add,map_mul,
    map_zero,hx,hy,hxx,hxy,hyy,hr,hs,mul_zero,add_zero,zero_add] at h₁ h₂
  simp only [h₁,mul_zero,zero_add] at h₂
  exact ⟨Ideal.Quotient.eq_zero_iff_mem.mp h₁,Ideal.Quotient.eq_zero_iff_mem.mp h₂⟩

end Reduced
end Heat.Flows
