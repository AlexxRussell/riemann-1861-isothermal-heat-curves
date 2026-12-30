module

public import Heat.Flows.ReducedThird

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Reduced
open Heat.Helmholtz.Fiber.Order Bivariate

variable {p : Labels} {f g : germs p}

variable {D L : Coeff p} {R : Residual p} {J : Ideal (germs p)}

lemma Third.prolong (hj : Third J f) (hd : D.transverse f = 0)
    (hR : R.act f = 0) (hu : IsUnit (D.resultant R.r R.s)) :
    X (X (X (X f))) ∈ J ∧ X (X (X (Y f))) ∈ J ∧ X (X (Y (Y f))) ∈ J := by
  let pr := Ideal.Quotient.mk J
  have hz : ∀ t : germs p, t ∈ J → pr t = 0 := fun _ ht => Ideal.Quotient.eq_zero_iff_mem.mpr ht
  have hu' : IsUnit ((pr R.r)^2-pr R.r*pr R.s*pr D.b+(pr R.s)^2*pr D.a) := by
    simpa only [Coeff.resultant,map_add,map_sub,map_mul,map_pow] using hu.map pr
  have h₁ := congrArg pr (congrArg (diff e₁) hR)
  have h₂ := congrArg pr (congrArg (diff e₂) hR)
  have h₃ := congrArg pr (congrArg (diff e₁) (congrArg (diff e₁) hd))
  have hx := hz _ hj.x
  have hy := hz _ hj.y
  have hxx := hz _ hj.xx
  have hxy := hz _ hj.xy
  have hyy := hz _ hj.yy
  have hr := hz _ hj.xxx
  have hs := hz _ hj.xxy
  have ht := hz _ (hj.fill hd).1
  simp only [X,Y] at hx hy hxx hxy hyy hr hs ht
  simp only [Residual.act,Coeff.transverse,Coeff.op,X,Y,diff_add,diff_mul,diff_zero,diff_yx,
    map_add,map_mul,map_zero,hx,hy,hxx,hxy,hyy,hr,hs,ht,mul_zero,
    add_zero,zero_add] at h₁ h₂ h₃
  obtain ⟨hr',hs',ht'⟩ := solve_top hu' h₁ h₂ h₃
  exact ⟨Ideal.Quotient.eq_zero_iff_mem.mp hr',Ideal.Quotient.eq_zero_iff_mem.mp hs',
    Ideal.Quotient.eq_zero_iff_mem.mp ht'⟩

lemma Third.next {n : ℕ} (hj : Third (vanish p n) f) (hd : D.transverse f = 0)
    (hR : R.act f = 0) (hu : IsUnit (D.resultant R.r R.s)) : Third (vanish p (n+1)) f := by
  obtain ⟨hxyy,hyyy⟩ := hj.fill hd
  obtain ⟨a,b,c⟩ := hj.prolong hd hR hu
  exact ⟨⟨succ_jet.mpr ⟨hj.value,hj.x,hj.y⟩,
    succ_jet.mpr ⟨hj.x,hj.xx,by rw [yx];exact hj.xy⟩,
    succ_jet.mpr ⟨hj.y,hj.xy,hj.yy⟩,
    succ_jet.mpr ⟨hj.xx,hj.xxx,by rw [yx,yx];exact hj.xxy⟩,
    succ_jet.mpr ⟨hj.xy,hj.xxy,by rw [yx];exact hxyy⟩,
    succ_jet.mpr ⟨hj.yy,hxyy,hyyy⟩⟩,
    succ_jet.mpr ⟨hj.xxx,a,by rw [yx,yx,yx];exact b⟩,
    succ_jet.mpr ⟨hj.xxy,b,by rw [yx,yx];exact c⟩⟩

end Reduced
end Heat.Flows
