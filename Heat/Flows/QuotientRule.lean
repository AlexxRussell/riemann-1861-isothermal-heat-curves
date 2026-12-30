module

public import Heat.Flows.ShiftRigidity
public import Mathlib.RingTheory.Localization.FractionRing

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace QuotientRule

variable {R K : Type*} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
local notation "ι" => algebraMap R K

theorem present (R : Type*) [CommRing R] [IsDomain R] (K : Type*) [Field K] [Algebra R K]
    [IsFractionRing R K] (x : K) :
    ∃ a b : R, algebraMap R K b ≠ 0 ∧ algebraMap R K a = x * algebraMap R K b := by
  obtain ⟨a,b,hb,he⟩ := IsFractionRing.div_surjective R x
  have hn : algebraMap R K b ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
  exact ⟨a,b,hn,(div_eq_iff hn).mp he⟩

variable (d : Derivation ℤ R R)

/-- Quotient rule independent of the presentation of the fraction. -/
theorem quotient (x : K) : ∃ v : K, ∀ a b, ι a = x * ι b →
    ι (d a) = v * ι b + x * ι (d b) := by
  obtain ⟨a,b,hb,he⟩ := present R K x
  refine ⟨(ι (d a) - x * ι (d b)) / ι b,fun c e hc => ?_⟩
  have h : a * e = c * b := by
    apply IsFractionRing.injective R K
    rw [map_mul,map_mul,he,hc]
    ring
  have hd := congrArg (fun a => ι (d a)) h
  simp only [Derivation.leibniz,smul_eq_mul,map_add,map_mul,he,hc] at hd
  field_simp
  linear_combination -hd

def lift (d : Derivation ℤ R R) (x : K) : K := (quotient d x).choose

lemma equation {x : K} {a b : R} (he : ι a = x * ι b) :
    ι (d a) = lift d x * ι b + x * ι (d b) := (quotient d x).choose_spec _ _ he

lemma lift_add (x y : K) : lift d (x+y) = lift d x + lift d y := by
  obtain ⟨a,b,hb,hx⟩ := present R K x
  obtain ⟨c,e,he,hy⟩ := present R K y
  apply mul_right_cancel₀ (mul_ne_zero hb he)
  have h : ι (a * e + c * b) = (x+y) * ι (b * e) := by
    rw [map_add,map_mul,map_mul,map_mul,hx,hy]
    ring
  have ha := equation d h
  simp only [Derivation.leibniz,smul_eq_mul,map_add,map_mul,equation d hx,equation d hy,
    hx,hy] at ha
  linear_combination -ha

lemma lift_mul (x y : K) : lift d (x*y) = x * lift d y + y * lift d x := by
  obtain ⟨a,b,hb,hx⟩ := present R K x
  obtain ⟨c,e,he,hy⟩ := present R K y
  apply mul_right_cancel₀ (mul_ne_zero hb he)
  have h : ι (a*c) = (x*y) * ι (b*e) := by
    rw [map_mul,map_mul,hx,hy]
    ring
  have ha := equation d h
  simp only [Derivation.leibniz,smul_eq_mul,map_add,map_mul,equation d hx,equation d hy,
    hx,hy] at ha
  linear_combination -ha

def extend (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K] :
    Derivation ℤ K K :=
  let f : K →+ K := {
    toFun := lift d
    map_zero' := by simpa using lift_mul d (0:K) 0
    map_add' := lift_add d }
  Derivation.mk' f.toIntLinearMap (fun a b => lift_mul d a b)

@[simp] theorem extend_map (a : R) : extend d K (ι a) = ι (d a) := by
  have he := equation d (show ι a = ι a * ι 1 by rw [map_one,mul_one])
  rw [Derivation.map_one_eq_zero,map_zero,map_one,mul_one,mul_zero,add_zero] at he
  exact he.symm

end QuotientRule
end Heat.Flows
