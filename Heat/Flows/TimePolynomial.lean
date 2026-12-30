module

public import Heat.Flows.TimeSpace

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace TimeSpace
open Snapshot Polynomial Thermal

variable {I : Set ℝ} {U V W : Submodule ℝ (I → ℝ)} {P : ℝ[X]} {t : ℝ}

lemma derivative_compatible (hu : closed U) (hv : closed V) (hs : U ≤ V) (u : U) :
    hv.D (Submodule.inclusion hs u) = Submodule.inclusion hs (hu.D u) := by
  apply Subtype.ext
  funext t
  exact (hv.derivative _ t).unique (hu.derivative _ t)

lemma powers (hu : closed U) (hv : closed V) (hs : U ≤ V) (u : U) (j : ℕ) :
    (hv.D ^ j) (Submodule.inclusion hs u) = Submodule.inclusion hs ((hu.D ^ j) u) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ',pow_succ',mul_apply_eq_comp,ih,mul_apply_eq_comp,derivative_compatible hu]

lemma polynomial (hu : closed U) (hv : closed V) (hs : U ≤ V) (u : U) (P : ℝ[X]) :
    aeval hv.D P (Submodule.inclusion hs u) = Submodule.inclusion hs (aeval hu.D P u) := by
  rw [aeval_eq_sum_range,aeval_eq_sum_range]
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,powers hu hv hs,map_sum,map_smul]

lemma divides (hu : closed U) (hv : closed V) (hs : U ≤ V) (h : aeval hv.D P = 0) :
    minpoly ℝ hu.D ∣ P := by
  apply minpoly.dvd
  ext u : 1
  apply Submodule.inclusion_injective hs
  rw [←polynomial hu hv hs,h,LinearMap.zero_apply,LinearMap.zero_apply,map_zero]

lemma kills_sup (hu : closed U) (hv : closed V) (hu' : aeval hu.D P = 0)
    (hv' : aeval hv.D P = 0) : aeval (hu.sup hv).D P = 0 := by
  ext w : 1
  obtain ⟨u,hu₁,v,hv₁,he⟩ := Submodule.mem_sup.mp w.property
  have hh : w = Submodule.inclusion (le_sup_left : U ≤ U ⊔ V) ⟨u,hu₁⟩ +
      Submodule.inclusion (le_sup_right : V ≤ U ⊔ V) ⟨v,hv₁⟩ := Subtype.ext he.symm
  rw [hh,map_add,polynomial hu,polynomial hv,hu',hv']
  simp

end TimeSpace
end Heat.Flows
