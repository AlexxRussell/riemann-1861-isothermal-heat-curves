module

public import Heat.Flows.FixedEpsilon

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Fixed
open Snapshot Heat.Helmholtz Quadratic Thermal FiniteHeat

variable {B : Set Point} {I : Set ℝ} {a b : Scalar} {p d : Point} {u : ℝ → Scalar}
    {E : Point → Point → Prop} {t s : ℝ}

open TimeSpace Polynomial
variable {e : Point} {W : Submodule ℝ (I → ℝ)} {P : ℝ[X]}

lemma all_traces (h : Chart B a b) (hp : p ∈ B)
    (hd : projection a b p d = e₁) (he : projection a b p e = e₂) (v : Point) :
    traces B (fibres a b) I p v ≤
      traces B (fibres a b) I p d ⊔ traces B (fibres a b) I p e := by
  apply Submodule.span_le.mpr
  rintro _ ⟨u,hu,rfl⟩
  have d₁ : gradient a p ⬝ᵥ d = 1 := congrFun hd 0
  have d₂ : gradient b p ⬝ᵥ d = 0 := congrFun hd 1
  have e₁' : gradient a p ⬝ᵥ e = 0 := congrFun he 0
  have e₂' : gradient b p ⬝ᵥ e = 1 := congrFun he 1
  refine Submodule.mem_sup.mpr ⟨_,Submodule.smul_mem _ (gradient a p ⬝ᵥ v)
    (trace_mem hu p d),_,Submodule.smul_mem _ (gradient b p ⬝ᵥ v) (trace_mem hu p e),?_⟩
  funext t
  obtain ⟨r,s,heq⟩ := has_value h hp hu.1 (fun s hs => on_components (hu.2 s hs)) t.property
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,signal,heq,d₁,d₂,e₁',e₂']
  ring

lemma iterated (ho : IsOpen B) (hi : IsOpen I) (hu : solves B E I u) (n : ℕ) :
    solves B E I (timeLap^[n] u) := by
  induction n with
  | zero => exact hu
  | succ n ih => rw [Function.iterate_succ_apply']; exact ih.lap ho hi

theorem power (ho : IsOpen B) (hi : IsOpen I) (hp : p ∈ B)
    (hu : solves B E I u) (hw : closed W) {f : W} (hf : f.val = signal u I p d)
    (k : ℕ) : ((hw.D ^ k) f).val = signal (timeLap^[k] u) I p d := by
  induction k with
  | zero => exact hf
  | succ k ih =>
    rw [pow_succ',mul_apply_eq_comp,Function.iterate_succ_apply']
    funext t
    have he := hw.derivative ((hw.D ^ k) f) t
    exact he.unique ((value_deriv ho hi (iterated ho hi hu k).1 hp t.property d).congr_of_eventuallyEq
      ((hi.eventually_mem t.property).mono fun s hs => by rw [ih,inside hs];rfl))

def applied (P : ℝ[X]) (u : ℝ → Scalar) (p : Point) (t : ℝ) : Point :=
  ∑ i ∈ Finset.range (P.natDegree+1), P.coeff i • gradient ((timeLap^[i] u) t) p

theorem applied_eval (ho : IsOpen B) (hi : IsOpen I) (hp : p ∈ B)
    (hu : solves B E I u) (hw : closed W) {f : W} (hf : f.val = signal u I p d)
    (P : ℝ[X]) (t : I) :
    applied P u p t ⬝ᵥ d = (aeval hw.D P f).val t := by
  rw [applied,sum_dotProduct,aeval_eq_sum_range,LinearMap.sum_apply,Submodule.coe_sum,
    Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => by
    rw [smul_dotProduct,LinearMap.smul_apply,Submodule.coe_smul_of_tower,Pi.smul_apply,
      power ho hi hp hu hw hf]
    rfl

end Fixed
end Heat.Flows
