module

public import Heat.Flows.FieldSpace

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Fields
open Snapshot Thermal FiniteHeat Polynomial

variable {B : Set Point} {I : Set ℝ} {E : Point → Point → Prop} {a b : Scalar}
    {p : Point} {t : ℝ} {u v : ℝ → Scalar} {ho : IsOpen B} {hi : IsOpen I}

def atTime (ho : IsOpen B) (hi : IsOpen I) (E : Point → Point → Prop) (r : I) :
    space ho hi E →ₗ[ℝ] core ho E where
  toFun f := ⟨f.val r,by
    obtain ⟨u,hu,rfl⟩ := represent f
    exact (mem_core ho).mpr (hu.slice ho hi r.property)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma generator_at (hu : solves B E I u) (r : I) :
    generator ho E (atTime ho hi E r (asField ho hi hu)) =
      atTime ho hi E r (asField ho hi (hu.lap ho hi)) := by
  apply Subtype.ext
  funext x
  exact lap_congr ((ho.eventually_mem x.property).mono fun y hy =>
    extend_mem (view B (u r)) hy)

def D (ho : IsOpen B) (hi : IsOpen I) (E : Point → Point → Prop) :
    Module.End ℝ (space ho hi E) where
  toFun f := ⟨fun r => (generator ho E (atTime ho hi E r f)).val,by
    obtain ⟨u,hu,rfl⟩ := represent f
    refine ⟨_,hu.lap ho hi,?_⟩
    funext r
    rw [generator_at]
    rfl⟩
  map_add' f g := by
    apply Subtype.ext
    funext r
    change (generator ho E (atTime ho hi E r (f+g))).val = _
    rw [map_add,map_add]
    rfl
  map_smul' c f := by
    apply Subtype.ext
    funext r
    change (generator ho E (atTime ho hi E r (c • f))).val = _
    rw [map_smul,map_smul]
    rfl

lemma D_apply (hu : solves B E I u) :
    D ho hi E (asField ho hi hu) = asField ho hi (hu.lap ho hi) := by
  apply Subtype.ext
  funext r
  exact congrArg Subtype.val (generator_at (ho := ho) (hi := hi) hu r)

lemma D_power (hu : solves B E I u) (n : ℕ) :
    (D ho hi E ^ n) (asField ho hi hu) = asField ho hi (Fixed.iterated ho hi hu n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ',mul_apply_eq_comp,ih,D_apply]
    apply Subtype.ext
    change onDomain B I (timeLap (timeLap^[n] u)) = onDomain B I (timeLap^[n+1] u)
    rw [Function.iterate_succ_apply']

lemma D_aeval (hu : solves B E I u) (P : ℝ[X]) :
    (aeval (D ho hi E) P (asField ho hi hu)).val = onDomain B I (Fixed.response P u) := by
  rw [aeval_eq_sum_range,LinearMap.sum_apply,Submodule.coe_sum]
  funext r y
  simp only [onDomain,Fixed.response,Finset.sum_apply,LinearMap.smul_apply,D_power hu,
    Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul]
  rfl

end Fields
end Heat.Flows
