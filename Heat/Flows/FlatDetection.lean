module

public import Heat.Flows.FlatSpectral

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Reduced
open Heat.Helmholtz.Fiber.Order Bivariate

variable {p : Labels} {f g : germs p}


namespace Flat
variable {D L : Coeff p}

variable {R : Residual p} {a b m n u v : germs p} {S T : System p}


lemma Test.quadratic (h : S.Normal D L 1) (e : Test S 1 a b m n u v) :
    m = 0 ∧ n = 0 := by
  have hz := congrFun e 0
  have hk := congrFun e 3
  have he := congrFun h.ll 0
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,h.xx,h.xy] at hz hk
  rw [System.op] at he
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at he
  have hh : L.a*S.dx (S.dx (basis p 0)) 0 + L.b*S.dx (S.dy (basis p 0)) 0 = 1 := by
    rw [h.x,h.y] at he ⊢
    simp only [show basis p 1 0 = 0 from by simp [basis],
      show basis p 2 0 = 0 from by simp [basis],show basis p 0 0 = 1 from by simp [basis],
      mul_zero,add_zero,mul_one] at he
    exact he
  have ht : m*L.b - n*L.a = 0 := by simpa [basis,sub_eq_add_neg] using hk
  have hw : m*S.dx (S.dx (basis p 0)) 0 + n*S.dx (S.dy (basis p 0)) 0 = 0 := by
    simpa [basis] using hz
  constructor
  · linear_combination L.a * hw + S.dx (S.dy (basis p 0)) 0 * ht - m * hh
  · linear_combination L.b * hw - S.dx (S.dx (basis p 0)) 0 * ht - n * hh

lemma test_both (h : T.Normal D L 1)
    (e : Test S 0 a b m n u v) (k : Test T 1 a b m n u v) :
    a = 0 ∧ b = 0 ∧ m = 0 ∧ n = 0 ∧ u = 0 ∧ v = 0 := by
  obtain ⟨hm,hn⟩ := Test.quadratic h k
  simp only [Test,hm,hn,show scalar p 0 = 0 from rfl,show scalar p 1 = 1 from rfl,
    zero_smul,smul_zero,one_smul,add_zero,zero_add] at e k
  have hu : u = 0 := by simpa [basis] using congrFun e 1
  have hv : v = 0 := by simpa [basis] using congrFun e 2
  rw [hu,hv,zero_smul,zero_smul,add_zero,add_zero] at k
  exact ⟨by simpa [basis] using congrFun k 1,by simpa [basis] using congrFun k 2,hm,hn,hu,hv⟩

theorem detects (hq : IsUnit (D.resultant L.a L.b))
    (hs : S.Normal D L 0) (ht : T.Normal D L 1)
    (he : S.residual R (basis p 0) = 0) (hk : T.residual R (basis p 0) = 0) :
    flat R := by
  obtain ⟨c,d,h⟩ := split_top hq R
  obtain ⟨rfl,rfl,hm,hn,hu,hv⟩ := test_both ht (h.test hs he) (h.test ht hk)
  have hr := h.r
  have hs' := h.s
  simp only [rest,zero_mul,add_zero,sub_zero] at hr hs' hm hn hu hv
  change (⟨R.r,R.s,R.m,R.n,R.u,R.v⟩ : Residual p) = _
  rw [hr,hs',hm,hn,hu,hv]

end Flat
end Reduced
end Heat.Flows
