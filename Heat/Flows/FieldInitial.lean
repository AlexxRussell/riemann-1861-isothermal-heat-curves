module

public import Heat.Flows.FieldSite

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Fields
open Snapshot Thermal FiniteHeat Polynomial

variable {B : Set Point} {I : Set ℝ} {E : Point → Point → Prop} {a b : Scalar}
    {p : Point} {t : ℝ} {u v : ℝ → Scalar} {ho : IsOpen B} {hi : IsOpen I}

variable {P : ℝ[X]}
open TimeSpace

lemma atTime_D (f : space ho hi E) (r : I) :
    atTime ho hi E r (D ho hi E f) = generator ho E (atTime ho hi E r f) := rfl

lemma atTime_power (f : space ho hi E) (r : I) (k : ℕ) :
    atTime ho hi E r ((D ho hi E ^ k) f) = (generator ho E ^ k) (atTime ho hi E r f) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ',pow_succ',mul_apply_eq_comp,mul_apply_eq_comp,atTime_D,ih]

lemma atTime_polynomial (f : space ho hi E) (r : I) (P : ℝ[X]) :
    atTime ho hi E r (aeval (D ho hi E) P f) =
      aeval (generator ho E) P (atTime ho hi E r f) := by
  rw [aeval_eq_sum_range,aeval_eq_sum_range]
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul,atTime_power]

lemma jet_values (f : space ho hi E) (r : I) (x : B) (n : ℕ) (j : Fin n) :
    jet (site_closed ho hi E x) n r ((site ho hi E x).rangeRestrict f) j =
      ((generator ho E ^ j.val) (atTime ho hi E r f)).val x := by
  simp only [jet,LinearMap.coe_mk,AddHom.coe_mk,inside r.property,site_power]
  rw [←atTime_power]
  rfl

/-- A single time slice determines the field in both time directions.
There is no growth assumption and the spatial space need not be finite. -/
theorem initial_injective (hj : IsPreconnected I) (r : I) (hm : P.Monic)
    (he : aeval (D ho hi E) P = 0) : Function.Injective (atTime ho hi E r) := by
  intro f g hfg
  apply Subtype.ext
  funext s x
  have hJ := jet_injective (site_closed ho hi E x) hi hj r.property hm
    (site_equation ho hi E x he)
  have hh : (site ho hi E x).rangeRestrict f = (site ho hi E x).rangeRestrict g := by
    apply hJ
    funext j
    rw [jet_values,jet_values,hfg]
  exact congrFun (congrArg Subtype.val hh) s

theorem rank_three (h : Chart B a b) (hc : IsPreconnected B) (hp : p ∈ B)
    (hi : IsOpen I) (hj : IsPreconnected I) (ht : t ∈ I)
    (hr : ∀ x ∈ B, ∀ v, Fixed.direction a b x v → Fixed.small B (fibres a b) I x v 3) :
    ∃ P : ℝ[X], P.Monic ∧ P.natDegree ≤ 3 ∧
      aeval (D h.dom hi (fibres a b)) (X*P) = 0 ∧
      (∀ r : I, Function.Injective (atTime h.dom hi (fibres a b) r)) ∧
      FiniteDimensional ℝ (↥(space h.dom hi (fibres a b)) ⧸
        LinearMap.ker (aeval (D h.dom hi (fibres a b)) P)) ∧
      Module.finrank ℝ (↥(space h.dom hi (fibres a b)) ⧸
        LinearMap.ker (aeval (D h.dom hi (fibres a b)) P)) ≤ 1 := by
  obtain ⟨P,hm,hd,hP⟩ := Fixed.constant_polynomial h hc ⟨p,hp⟩ hi hj ht hr
  have hz := polynomial_zero h.dom hc hp hi hj ht hP
  exact ⟨P,hm,hd,hz,fun r => initial_injective hj r (monic_X.mul hm) hz,
    codimension h.dom hc hp hi hj ht hP⟩

end Fields
end Heat.Flows
