module

public import Heat.Flows.TimePolynomial

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace TimeSpace
open Snapshot Polynomial Thermal

variable {I : Set ℝ} {U V W : Submodule ℝ (I → ℝ)} {P : ℝ[X]} {t : ℝ}

/-- The companion matrix acts on jets listed in increasing order. -/
def companion (P : ℝ[X]) :
    (Fin P.natDegree → ℝ) →L[ℝ] (Fin P.natDegree → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v i => if h : i.val+1 < P.natDegree then v ⟨i.val+1,h⟩
        else -(∑ j, P.coeff j.val * v j)
      map_add' := fun v w => by
        funext i
        by_cases hh : i.val+1 < P.natDegree <;>
          simp [hh,mul_add,Finset.sum_add_distrib,add_comm]
      map_smul' := fun c v => by
        funext i
        by_cases hh : i.val+1 < P.natDegree <;>
          simp [hh,Finset.mul_sum,mul_left_comm] }

def jet (h : closed V) (n : ℕ) (t : ℝ) : V →ₗ[ℝ] (Fin n → ℝ) where
  toFun f i := extension I ((h.D ^ i.val) f).val t
  map_add' f g := by funext i; simp
  map_smul' c f := by funext i; simp

lemma recurrence (h : closed V) (hm : P.Monic) (he : aeval h.D P = 0) (f : V) (t : I) :
    ((h.D ^ P.natDegree) f).val t = -(∑ j : Fin P.natDegree,
      P.coeff j.val * jet h P.natDegree t f j) := by
  rw [aeval_eq_sum_range,Finset.sum_range_succ,hm.coeff_natDegree,one_smul] at he
  rw [←Fin.sum_univ_eq_sum_range] at he
  have hh := congrArg (fun A : Module.End ℝ V => (A f).val t) he
  rw [eq_neg_iff_add_eq_zero,add_comm]
  simpa only [LinearMap.add_apply,LinearMap.sum_apply,LinearMap.smul_apply,
    Submodule.coe_add,Submodule.coe_sum,Submodule.coe_smul_of_tower,Pi.add_apply,
    Finset.sum_apply,Pi.smul_apply,smul_eq_mul,jet,LinearMap.coe_mk,AddHom.coe_mk,inside t.property,
    LinearMap.zero_apply,Submodule.coe_zero,Pi.zero_apply] using hh

lemma jet_ode (h : closed V) (hm : P.Monic) (he : aeval h.D P = 0) (f : V) (ht : t ∈ I) :
    HasDerivAt (fun r => jet h P.natDegree r f)
      (companion P (jet h P.natDegree t f)) t := by
  rw [hasDerivAt_pi]
  intro i
  have hd := h.derivative ((h.D ^ i.val) f) ⟨t,ht⟩
  apply hd.congr_deriv
  change (h.D ((h.D ^ i.val) f)).val ⟨t,ht⟩ =
    if hh : i.val+1 < P.natDegree then jet h P.natDegree t f ⟨i.val+1,hh⟩
    else -(∑ j : Fin P.natDegree, P.coeff j.val * jet h P.natDegree t f j)
  split
  · simp [jet,inside ht,pow_succ',mul_apply_eq_comp]
  next hh =>
    have hi : P.natDegree = i.val+1 := le_antisymm (not_lt.mp hh) i.isLt
    have he' := recurrence h hm he f ⟨t,ht⟩
    conv_lhs at he' => rw [hi,pow_succ',mul_apply_eq_comp]
    exact he'


theorem jet_injective (h : closed V) (hi : IsOpen I) (hc : IsPreconnected I)
    (ht : t ∈ I) (hm : P.Monic) (he : aeval h.D P = 0) :
    Function.Injective (jet h P.natDegree t) := by
  intro f g hfg
  by_cases hn : P.natDegree = 0
  · rw [aeval_eq_sum_range,Finset.sum_range_succ,hm.coeff_natDegree,one_smul,hn,
      Finset.range_zero,Finset.sum_empty,zero_add,pow_zero] at he
    have hx (w : V) : w = 0 := by
      change (1 : Module.End ℝ V) w = 0
      rw [he,LinearMap.zero_apply]
    exact (hx f).trans (hx g).symm
  obtain ⟨v,hv⟩ := evolve_unique _ hi hc ht (fun _ hs => jet_ode h hm he f hs)
  obtain ⟨w,hw⟩ := evolve_unique _ hi hc ht (fun _ hs => jet_ode h hm he g hs)
  have hvw : v = w := evolve_injective (companion P) t
    ((hv t ht).symm.trans (hfg.trans (hw t ht)))
  apply Subtype.ext
  funext s
  have hh := congrFun ((hv s s.property).trans
    ((congrArg (fun v => evolve (companion P) v s) hvw).trans (hw s s.property).symm))
      (⟨0,Nat.pos_of_ne_zero hn⟩ : Fin P.natDegree)
  simpa [jet,inside s.property] using hh

theorem bound (h : closed V) (hi : IsOpen I) (hc : IsPreconnected I)
    (ht : t ∈ I) (hm : P.Monic) (he : aeval h.D P = 0) :
    Module.finrank ℝ V ≤ P.natDegree := by
  have hh := LinearMap.finrank_le_finrank_of_injective (jet_injective h hi hc ht hm he)
  simpa using hh

end TimeSpace
end Heat.Flows
