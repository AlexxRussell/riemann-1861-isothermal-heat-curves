module

public import Heat.Helmholtz.GermSeparated

@[expose] public section

/-! The two normalized equations have no cubic symbol. The determinant
of the four prolonged rows is exactly the resultant. Work over a ring
so the statement applies at every order of vanishing. -/

noncomputable section
namespace Heat.Helmholtz.Fiber
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


namespace Order

open Bivariate


lemma cubic {R : Type*} [CommRing R] {c d a b x y z w : R}
    (hr : IsUnit (c^2-4*c*d*b+4*d^2*a))
    (hx : c*x+2*d*y = 0) (hy : c*y+2*d*z = 0)
    (hz : a*x+2*b*y+z = 0) (hw : a*y+2*b*z+w = 0) :
    x = 0 ∧ y = 0 ∧ z = 0 ∧ w = 0 := by
  have hx' : x = 0 := hr.mul_left_cancel (by
    linear_combination (c-4*d*b)*hx - 2*d*hy + 4*d^2*hz)
  have hy' : y = 0 := hr.mul_left_cancel (by
    linear_combination 2*d*a*hx + c*hy - 2*c*d*hz)
  have hz' : z = 0 := by simpa [hx',hy'] using hz
  exact ⟨hx',hy',hz',by simpa [hy',hz'] using hw⟩

structure System (p : Labels) where
  c : germs p
  d : germs p
  a : germs p
  b : germs p
  u : germs p
  v : germs p
  μ : germs p

variable {p : Labels} {f g : germs p} {s : System p}

def System.res (s : System p) := s.c^2-4*s.c*s.d*s.b+4*s.d^2*s.a

structure Solution (s : System p) (f : germs p) : Prop where
  left : s.c*X (X f) + 2*s.d*X (Y f) + s.u*X f + s.v*Y f = s.μ*f
  right : s.a*X (X f) + 2*s.b*X (Y f) + Y (Y f) = 0

structure Jet (I : Ideal (germs p)) (f : germs p) : Prop where
  value : f ∈ I
  x : X f ∈ I
  y : Y f ∈ I
  xx : X (X f) ∈ I
  xy : X (Y f) ∈ I
  yy : Y (Y f) ∈ I

lemma Solution.sub (hf : Solution s f) (hg : Solution s g) : Solution s (f-g) := by
  constructor
  · simp only [X,Y,diff_sub]
    linear_combination hf.left - hg.left
  simp only [X,Y,diff_sub]
  linear_combination hf.right - hg.right

lemma diff_two (p v : Labels) : diff v (2 : germs p) = 0 := by
  rw [show (2 : germs p) = 1+1 by ring,diff_add,diff_one,zero_add]

lemma diff_yx (f : germs p) : diff e₂ (diff e₁ f) = diff e₁ (diff e₂ f) := yx f

lemma Solution.prolong {I : Ideal (germs p)} (hs : Solution s f) (hr : IsUnit s.res)
    (hj : Jet I f) : X (X (X f)) ∈ I ∧ X (X (Y f)) ∈ I ∧ X (Y (Y f)) ∈ I ∧
    Y (Y (Y f)) ∈ I := by
  let π := Ideal.Quotient.mk I
  have hz : ∀ t : germs p, t ∈ I → π t = 0 := fun _ ht => Ideal.Quotient.eq_zero_iff_mem.mpr ht
  have hr' : IsUnit ((π s.c)^2-4*π s.c*π s.d*π s.b+4*(π s.d)^2*π s.a) := by
    simpa only [System.res,map_add,map_sub,map_mul,map_pow,map_ofNat] using hr.map π
  have h₁ := congrArg π (congrArg (diff e₁) hs.left)
  have h₂ := congrArg π (congrArg (diff e₂) hs.left)
  have h₃ := congrArg π (congrArg (diff e₁) hs.right)
  have h₄ := congrArg π (congrArg (diff e₂) hs.right)
  have h₀ := hz _ hj.value
  have hx := hz _ hj.x
  have hy := hz _ hj.y
  have hxx := hz _ hj.xx
  have hxy := hz _ hj.xy
  have hyy := hz _ hj.yy
  simp only [X,Y] at hx hy hxx hxy hyy
  simp only [X,Y,diff_add,diff_mul,diff_two,diff_zero,diff_yx,map_add,map_mul,map_ofNat,map_zero,
    h₀,hx,hy,hxx,hxy,hyy,zero_mul,mul_zero,add_zero,zero_add] at h₁ h₂ h₃ h₄
  obtain ⟨a,b,c,d⟩ := cubic hr' h₁ h₂ h₃ h₄
  exact ⟨Ideal.Quotient.eq_zero_iff_mem.mp a,Ideal.Quotient.eq_zero_iff_mem.mp b,
    Ideal.Quotient.eq_zero_iff_mem.mp c,Ideal.Quotient.eq_zero_iff_mem.mp d⟩

end Order

end Heat.Helmholtz.Fiber
