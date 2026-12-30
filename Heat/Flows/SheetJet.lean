module

public import Heat.Helmholtz.PencilRank
public import Heat.Flows.FieldClassification

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace TwoSheet
open Heat.Helmholtz.Fiber.Order Heat.Flows.Bivariate

variable {p : Labels} {f g : germs p}

/-- Two sheet equations written with one pure second derivative eliminated.
The source g is the next spatial iterate. -/
structure Rows (p : Labels) extends System p where
  w : germs p
  z : germs p
  ν : germs p

structure Pair (s : Rows p) (f g : germs p) : Prop where
  left : s.c*X (X f) + 2*s.d*X (Y f) + s.u*X f + s.v*Y f = s.μ*g
  right : s.a*X (X f) + 2*s.b*X (Y f) + Y (Y f) + s.w*X f + s.z*Y f = s.ν*g

variable {s : Rows p}

lemma Pair.prolong {I : Ideal (germs p)} (hs : Pair s f g) (hr : IsUnit s.res)
    (hj : Jet I f) (hg : Jet I g) : X (X (X f)) ∈ I ∧ X (X (Y f)) ∈ I ∧ X (Y (Y f)) ∈ I ∧
    Y (Y (Y f)) ∈ I := by
  let pr := Ideal.Quotient.mk I
  have hz : ∀ t : germs p, t ∈ I → pr t = 0 := fun _ ht => Ideal.Quotient.eq_zero_iff_mem.mpr ht
  have hr' : IsUnit ((pr s.c)^2-4*pr s.c*pr s.d*pr s.b+4*(pr s.d)^2*pr s.a) := by
    simpa only [System.res,map_add,map_sub,map_mul,map_pow,map_ofNat] using hr.map pr
  have h₁ := congrArg pr (congrArg (diff e₁) hs.left)
  have h₂ := congrArg pr (congrArg (diff e₂) hs.left)
  have h₃ := congrArg pr (congrArg (diff e₁) hs.right)
  have h₄ := congrArg pr (congrArg (diff e₂) hs.right)
  have hx := hz _ hj.x
  have hy := hz _ hj.y
  have hxx := hz _ hj.xx
  have hxy := hz _ hj.xy
  have hyy := hz _ hj.yy
  have hg₀ := hz _ hg.value
  have hgx := hz _ hg.x
  have hgy := hz _ hg.y
  simp only [X,Y] at hx hy hxx hxy hyy hgx hgy
  simp only [X,Y,diff_add,diff_mul,Bivariate.diff_two,diff_yx,map_add,map_mul,map_ofNat,
    hx,hy,hxx,hxy,hyy,hg₀,hgx,hgy,zero_mul,mul_zero,add_zero,zero_add] at h₁ h₂ h₃ h₄
  obtain ⟨a,b,c,d⟩ := cubic hr' h₁ h₂ h₃ h₄
  exact ⟨Ideal.Quotient.eq_zero_iff_mem.mp a,Ideal.Quotient.eq_zero_iff_mem.mp b,
    Ideal.Quotient.eq_zero_iff_mem.mp c,Ideal.Quotient.eq_zero_iff_mem.mp d⟩

lemma Pair.next {n : ℕ} (hs : Pair s f g) (hj : Jet (vanish p n) f)
    (hg : Jet (vanish p n) g)
    (hu : IsUnit s.res) : Jet (vanish p (n+1)) f := by
  obtain ⟨a,b,c,d⟩ := hs.prolong hu hj hg
  exact ⟨succ_jet.mpr ⟨hj.value,hj.x,hj.y⟩,
    succ_jet.mpr ⟨hj.x,hj.xx,by rw [yx]; exact hj.xy⟩,succ_jet.mpr ⟨hj.y,hj.xy,hj.yy⟩,
    succ_jet.mpr ⟨hj.xx,a,by rw [yx,yx]; exact b⟩,
    succ_jet.mpr ⟨hj.xy,b,by rw [yx]; exact c⟩,
    succ_jet.mpr ⟨hj.yy,c,d⟩⟩

lemma Pair.first (hs : Pair s f g) (hu : evaluate p s.res ≠ 0)
    (h : datum s.toSystem f = 0) (hg : evaluate p g = 0) : Jet (vanish p 0) f := by
  have h₀ : evaluate p f = 0 := congrFun h 0
  have hx : evaluate p (X f) = 0 := congrFun h 1
  have hy : evaluate p (Y f) = 0 := congrFun h 2
  have hh : evaluate p (2*s.d*X (X f)-s.c*X (Y f)) = 0 := congrFun h 3
  have h₁ := congrArg (evaluate p) hs.left
  have h₂ := congrArg (evaluate p) hs.right
  simp only [System.res,map_add,map_sub,map_mul,map_ofNat,map_pow,
    hx,hy,hg,mul_zero,add_zero] at h₁ h₂ hh hu
  have hd : (evaluate p s.c)^2 + 4*(evaluate p s.d)^2 ≠ 0 := by
    intro hz
    have a : evaluate p s.c = 0 := by nlinarith [sq_nonneg (evaluate p s.d)]
    have b : evaluate p s.d = 0 := by nlinarith
    simp [a,b] at hu
  have hxx : evaluate p (X (X f)) = 0 := by
    apply mul_left_cancel₀ hd
    linear_combination evaluate p s.c * h₁ + 2 * evaluate p s.d * hh
  have hxy : evaluate p (X (Y f)) = 0 := by
    apply mul_left_cancel₀ hd
    linear_combination 2 * evaluate p s.d * h₁ - evaluate p s.c * hh
  have hyy : evaluate p (Y (Y f)) = 0 := by simpa [hxx,hxy] using h₂
  exact ⟨h₀,hx,hy,hxx,hxy,hyy⟩

end TwoSheet
end Heat.Flows
