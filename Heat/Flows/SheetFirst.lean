module

public import Heat.Flows.SheetBound

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace TwoSheet
open Heat.Helmholtz.Fiber.Order Heat.Flows.Bivariate

variable {p : Labels} {f g : germs p}

/-- When the symbols are proportional the second equation drops to
first order. A transverse derivative and the value then suffice. -/
structure Reduced (s : Rows p) (f g : germs p) : Prop where
  left : s.u*X f + s.v*Y f = s.μ*g
  right : s.a*X (X f) + 2*s.b*X (Y f) + Y (Y f) + s.w*X f + s.z*Y f = s.ν*g

variable {s : Rows p}

def norm (s : Rows p) := s.u^2-2*s.b*s.u*s.v+s.a*s.v^2

lemma square {R : Type*} [CommRing R] {a b u v x y z : R}
    (hr : IsUnit (u^2-2*b*u*v+a*v^2))
    (hx : u*x+v*y = 0) (hy : u*y+v*z = 0) (hz : a*x+2*b*y+z = 0) :
    x = 0 ∧ y = 0 ∧ z = 0 := by
  have hx' : x = 0 := hr.mul_left_cancel (by
    linear_combination (u-2*b*v)*hx - v*hy + v^2*hz)
  have hy' : y = 0 := hr.mul_left_cancel (by
    linear_combination a*v*hx + u*hy - u*v*hz)
  exact ⟨hx',hy',by simpa [hx',hy'] using hz⟩

structure One (I : Ideal (germs p)) (f : germs p) : Prop where
  value : f ∈ I
  x : X f ∈ I
  y : Y f ∈ I

lemma Reduced.prolong {I : Ideal (germs p)} (hs : Reduced s f g) (hr : IsUnit (norm s))
    (hj : One I f) (hg : One I g) :
    X (X f) ∈ I ∧ X (Y f) ∈ I ∧ Y (Y f) ∈ I := by
  let pr := Ideal.Quotient.mk I
  have hz : ∀ t : germs p, t ∈ I → pr t = 0 := fun _ ht => Ideal.Quotient.eq_zero_iff_mem.mpr ht
  have hr' : IsUnit ((pr s.u)^2-2*pr s.b*pr s.u*pr s.v+pr s.a*(pr s.v)^2) := by
    simpa only [norm,map_add,map_sub,map_mul,map_pow,map_ofNat] using hr.map pr
  have h₁ := congrArg pr (congrArg (diff e₁) hs.left)
  have h₂ := congrArg pr (congrArg (diff e₂) hs.left)
  have h₃ := congrArg pr hs.right
  have hx := hz _ hj.x
  have hy := hz _ hj.y
  have hg₀ := hz _ hg.value
  have hgx := hz _ hg.x
  have hgy := hz _ hg.y
  simp only [X,Y] at hx hy hgx hgy
  simp only [X,Y,diff_add,diff_mul,diff_yx,map_add,map_mul,map_ofNat,hx,hy,hg₀,hgx,hgy,
    mul_zero,add_zero,zero_add] at h₁ h₂ h₃
  obtain ⟨a,b,c⟩ := square hr' h₁ h₂ h₃
  exact ⟨Ideal.Quotient.eq_zero_iff_mem.mp a,Ideal.Quotient.eq_zero_iff_mem.mp b,
    Ideal.Quotient.eq_zero_iff_mem.mp c⟩

lemma Reduced.next {n : ℕ} (hs : Reduced s f g) (hj : One (vanish p n) f)
    (hg : One (vanish p n) g) (hu : IsUnit (norm s)) : One (vanish p (n+1)) f := by
  obtain ⟨a,b,c⟩ := hs.prolong hu hj hg
  exact ⟨succ_jet.mpr ⟨hj.value,hj.x,hj.y⟩,
    succ_jet.mpr ⟨hj.x,a,by rw [yx]; exact b⟩,succ_jet.mpr ⟨hj.y,b,c⟩⟩

end TwoSheet
end Heat.Flows
