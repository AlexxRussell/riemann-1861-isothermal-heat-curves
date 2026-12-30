module

public import Heat.Helmholtz.InversePole

@[expose] public section

/-! The translated reciprocal chart evaluates all seven rows at a single common null direction. -/

noncomputable section
namespace Heat.Helmholtz.Invertible
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs atPoint diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line hiding read

open ScalarJet (GA read lift solid cvanish)

open Conic Polynomial
open scoped Polynomial


variable {p : Point} {G : Fin 3 → germs p} {P : RingC} {n : ℕ} {a z : ℂ}

def slot (a z : ℂ) : Option ℂ := if z = 0 then none else some (z⁻¹ + a)

def amp (z : ℂ) := if z = 0 then (1:ℂ) else z^2

def pole (a z : ℂ) := amp z • direction (slot a z)

lemma amp_ne (z : ℂ) : amp z ≠ 0 := by
  unfold amp
  split
  · exact one_ne_zero
  exact pow_ne_zero _ (by assumption)

lemma pole_null (a z : ℂ) : Isotropic (pole a z) := by
  have h := direction_isotropic (slot a z)
  refine ⟨smul_ne_zero (amp_ne _) h.1,?_⟩
  rw [pole,smul_dotProduct,dotProduct_smul,h.2,smul_zero,smul_zero]

lemma slot_inj (a : ℂ) : Function.Injective (slot a) := by
  intro x y h
  by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> simp_all [slot]

lemma pole_incident {w : ℂ} (h : pole a z ⬝ᵥ pole a w = 0) : z = w := by
  rw [pole,pole,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul] at h
  exact slot_inj a (direction_incident ((mul_eq_zero.mp
    ((mul_eq_zero.mp h).resolve_left (amp_ne _))).resolve_left (amp_ne _)))

lemma turn_at_zero (a : ℂ) (h : P.natDegree ≤ n) : (turn a n P).eval 0 = P.coeff n := by
  rcases h.eq_or_lt with he|hl
  · rw [turn_zero a P he,←he]
    rfl
  rw [turn_apply,←coeff_zero_eq_eval_zero,coeff_reflect,revAt_zero,
    coeff_eq_zero_of_natDegree_lt (show (Polynomial.taylor a P).natDegree < n by rwa [natDegree_taylor]),
    coeff_eq_zero_of_natDegree_lt hl]

lemma turn_at (a z : ℂ) (h : P.natDegree ≤ 2*n) :
    (turn a (2*n) P).eval z = amp z ^ n * spot (slot a z) (2*n) P := by
  by_cases hz : z = 0
  · subst z
    simp [slot,amp,top_spot,turn_at_zero a h]
  let : _root_.Invertible z⁻¹ := invertibleOfNonzero (inv_ne_zero hz)
  have he := eval₂_reflect_mul_pow (RingHom.id ℂ) z⁻¹ (2*n) (Polynomial.taylor a P)
    (by rwa [natDegree_taylor])
  rw [invOf_eq_inv,inv_inv,eval₂_id,eval₂_id,taylor_eval,inv_pow,←div_eq_mul_inv] at he
  simp only [turn_apply,slot,amp,ite_eq_right hz,finite_spot,←pow_mul]
  exact (div_eq_iff (pow_ne_zero _ hz)).mp he |>.trans (mul_comm _ _)

lemma reciprocal_eval (a z : ℂ) (k : ℕ) (G : Fin 3 → germs p) :
    eval z ∘ reciprocal a (Conic.roots G) k = symbolC (pole a z) G k := by
  rw [pole,symbolC_scale,←spot_roots]
  funext i
  exact turn_at a z (principal_degree (adj G) k i)

lemma reciprocal_det (a z : ℂ) (i j k : ℕ) (G : Fin 3 → germs p) :
    let R := reciprocal a (Conic.roots G)
    (minor (R i) (R j) (R k)).eval z = detC (pole a z) G i j k := by
  simp only [detC,←reciprocal_eval,volumeC_formula,minor_formula,Function.comp_apply,
    eval_add,eval_sub,eval_mul]

end Heat.Helmholtz.Invertible
