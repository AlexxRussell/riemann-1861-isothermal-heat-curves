module

public import Heat.Flows.ReducedBound

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Reduced
open Heat.Helmholtz.Fiber.Order Bivariate

variable {p : Labels} {f g : germs p}

variable {D L : Coeff p} {R : Residual p} {J : Ideal (germs p)}
variable {V : Type*} [AddCommGroup V] [Module ℝ V]


/-- In order two, the observation for a pair of second order equations
is already injective without iterating the generator. -/
def half (f : germs p) := scalar p (1/2)*f

lemma twice_half (f : germs p) : 2*half f = f := by
  have h : 2 * scalar p (1/2) = 1 := by
    apply Subtype.ext
    apply Germ.coe_eq.mpr
    exact Eventually.of_forall fun _ => by norm_num
  rw [half,← mul_assoc,h,one_mul]

def pencil (D : Coeff p) (R : Residual p) : TwoSheet.Rows p :=
  ⟨⟨R.m,half R.n,D.a,half D.b,R.u,R.v,0⟩,D.c,D.d,0⟩

lemma pencil_res (D : Coeff p) (R : Residual p) :
    (pencil D R).res = D.resultant R.m R.n := by
  simp only [System.res,pencil,Coeff.resultant]
  conv_rhs =>
    rw [← twice_half R.n,← twice_half D.b]
  ring

lemma second_pair (h₁ : R.r = 0) (h₂ : R.s = 0) (hd : D.transverse f = 0)
    (hR : R.act f = 0) : TwoSheet.Pair (pencil D R) f 0 := by
  constructor
  · simp only [pencil,twice_half,mul_zero]
    simpa only [Residual.act,h₁,h₂,zero_mul,zero_add] using hR
  simp only [pencil,twice_half,mul_zero]
  unfold Coeff.transverse Coeff.op at hd
  linear_combination hd

theorem rank_four (e : TwoSheet.Model V p) (h₁ : R.r = 0) (h₂ : R.s = 0)
    (hu : evaluate p (D.resultant R.m R.n) ≠ 0)
    (hd : ∀ v, D.transverse (e.expr v) = 0) (hR : ∀ v, R.act (e.expr v) = 0) :
    FiniteDimensional ℝ V ∧ Module.finrank ℝ V ≤ 4 := by
  have ha : evaluate p (pencil D R).res ≠ 0 := by rwa [pencil_res]
  let o := TwoSheet.observation (A := 0) e (pencil D R) ha (by
    intro v
    have h₀ : e.expr 0 = 0 := by
      have h := e.add 0 0
      rw [zero_add] at h
      exact left_eq_add.mp h
    change TwoSheet.Pair _ _ (e.expr 0)
    rw [h₀]
    exact second_pair h₁ h₂ (hd v) (hR v))
  have hi : Function.Injective o.read := by
    apply (injective_iff_map_eq_zero _).mpr
    have hk := o.detects (LinearMap.ker o.read) (fun _ _ => Submodule.zero_mem _)
      (fun _ hv => LinearMap.mem_ker.mp hv)
    exact fun v hv => hk _ (LinearMap.mem_ker.mpr hv)
  refine ⟨FiniteDimensional.of_injective _ hi,?_⟩
  simpa using LinearMap.finrank_le_finrank_of_injective hi

end Reduced
end Heat.Flows
