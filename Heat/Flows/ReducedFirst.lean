module

public import Heat.Flows.ReducedSecond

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


structure One (J : Ideal (germs p)) (f : germs p) : Prop where
  val : f ∈ J
  x : X f ∈ J
  y : Y f ∈ J

lemma One.extend {u v : germs p} (hj : One J f)
    (hd : D.transverse f = 0) (hl : u*X f+v*Y f=0) (hu : IsUnit (D.resultant u v)) : Jet J f := by
  let pr := Ideal.Quotient.mk J
  have hu' : IsUnit ((pr u)^2-pr u*pr v*pr D.b+(pr v)^2*pr D.a) := by
    simpa only [Coeff.resultant,map_add,map_sub,map_mul,map_pow] using hu.map pr
  have hx : pr (X f) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hj.x
  have hy : pr (Y f) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hj.y
  have ha := congrArg pr (congrArg (diff e₁) hl)
  have hb := congrArg pr (congrArg (diff e₂) hl)
  have hc := congrArg pr hd
  simp only [X,Y] at hx hy
  simp only [Coeff.transverse,Coeff.op,X,Y,diff_add,diff_mul,diff_zero,diff_yx,map_add,map_mul,
    map_zero,hx,hy,mul_zero,add_zero,zero_add] at ha hb hc
  obtain ⟨a,b,c⟩ := solve_top hu' ha hb hc
  exact ⟨hj.val,hj.x,hj.y,Ideal.Quotient.eq_zero_iff_mem.mp a,
    Ideal.Quotient.eq_zero_iff_mem.mp b,Ideal.Quotient.eq_zero_iff_mem.mp c⟩

lemma One.zero {u v : germs p} (hd : D.transverse f = 0) (hl : u*X f+v*Y f=0)
    (hu : evaluate p (D.resultant u v) ≠ 0)
    (h₀ : evaluate p f = 0) (hh : evaluate p (v*X f-u*Y f) = 0) : f = 0 := by
  have hh' := congrArg (evaluate p) hl
  have hu' := hu
  simp only [Coeff.resultant,map_add,map_sub,map_mul,map_pow,map_zero] at hu' hh hh'
  have hn : (evaluate p u)^2+(evaluate p v)^2 ≠ 0 := by
    intro hz
    have a : evaluate p u = 0 := by nlinarith [sq_nonneg (evaluate p v)]
    have b : evaluate p v = 0 := by nlinarith
    simp [a,b] at hu'
  have h (n : ℕ) : One (vanish p n) f := by
    induction n with
    | zero =>
      refine ⟨h₀,zero_jet.mpr ?_,zero_jet.mpr ?_⟩
      · apply mul_left_cancel₀ hn
        linear_combination evaluate p u*hh' + evaluate p v*hh
      apply mul_left_cancel₀ hn
      linear_combination evaluate p v*hh' - evaluate p u*hh
    | succ n ih =>
      have hj := ih.extend hd hl (unit_of_ne hu)
      exact ⟨succ_jet.mpr ⟨hj.value,hj.x,hj.y⟩,
        succ_jet.mpr ⟨hj.x,hj.xx,by rw [yx];exact hj.xy⟩,
        succ_jet.mpr ⟨hj.y,hj.xy,hj.yy⟩⟩
  exact separated _ fun n => (h n).val

theorem rank_two (e : TwoSheet.Model V p) {u v : germs p}
    (hu : evaluate p (D.resultant u v) ≠ 0)
    (hd : ∀ z, D.transverse (e.expr z) = 0)
    (hl : ∀ z, u*X (e.expr z)+v*Y (e.expr z)=0) :
    FiniteDimensional ℝ V ∧ Module.finrank ℝ V ≤ 2 := by
  let M : V →ₗ[ℝ] Fin 2 → ℝ :=
    { toFun := fun z => ![evaluate p (e.expr z),evaluate p (v*X (e.expr z)-u*Y (e.expr z))]
      map_add' := by
        intro a b
        rw [e.add];funext i;fin_cases i <;> simp [X,Y];ring
      map_smul' := by
        intro c a
        rw [e.scale];funext i;fin_cases i <;> simp [X,Y];ring }
  have hi : Function.Injective M := by
    apply (injective_iff_map_eq_zero _).mpr
    exact fun z hz => e.separates _ (One.zero (hd z) (hl z) hu (congrFun hz 0) (congrFun hz 1))
  refine ⟨FiniteDimensional.of_injective _ hi,?_⟩
  simpa using LinearMap.finrank_le_finrank_of_injective hi

end Reduced
end Heat.Flows
