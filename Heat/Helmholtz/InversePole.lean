module

public import Heat.Helmholtz.InverseGraph

@[expose] public section

/-! Real structure and projective incidence on the conic, including the point at infinity. -/

noncomputable section
namespace Heat.Helmholtz.Invertible
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs atPoint diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line hiding read

open ScalarJet (GA read lift solid cvanish)

open Conic Polynomial
open scoped Polynomial


open ScalarJet (Reflected)
variable {p : Point} {G : Fin 3 → germs p} {v w : Direction} {s t : Option ℂ} {a z : ℂ}

lemma direction_incident (h : direction s ⬝ᵥ direction t = 0) : s = t := by
  cases s with
  | none =>
    cases t with
    | none => rfl
    | some y =>
      rw [direction_none,direction_some] at h
      simp only [dotProduct,Fin.sum_univ_three,Matrix.cons_val] at h
      exfalso
      apply (one_ne_zero : (1:ℂ) ≠ 0)
      linear_combination -2*h + (1+y^2)/2 * Complex.I_sq
  | some x =>
    cases t with
    | none =>
      rw [direction_none,direction_some] at h
      simp only [dotProduct,Fin.sum_univ_three,Matrix.cons_val] at h
      exfalso
      apply (one_ne_zero : (1:ℂ) ≠ 0)
      linear_combination -2*h + (1+x^2)/2 * Complex.I_sq
    | some y =>
      rw [direction_some,direction_some] at h
      simp only [dotProduct,Fin.sum_univ_three,Matrix.cons_val] at h
      suffices (x-y)^2 = 0 from congrArg some (sub_eq_zero.mp (eq_zero_of_pow_eq_zero this))
      linear_combination -2*h + (1+x^2)*(1+y^2)/2 * Complex.I_sq

lemma null_parallel (hv : Isotropic v) (hw : Isotropic w) (hd : v ⬝ᵥ w = 0) :
    ∃ c : ℂ, c ≠ 0 ∧ v = c • w := by
  obtain ⟨s,x,hx,rfl⟩ := hv.chart
  obtain ⟨t,y,hy,rfl⟩ := hw.chart
  rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul] at hd
  have he := direction_incident ((mul_eq_zero.mp ((mul_eq_zero.mp hd).resolve_left hx)).resolve_left hy)
  subst t
  exact ⟨x/y,div_ne_zero hx hy,by rw [smul_smul,div_mul_cancel₀ _ hy]⟩

lemma reflected_J (w : Direction) (k : ℕ) (f : germs p) :
    J (star w) k f = star (J w k f) := by
  induction k generalizing f with
  | zero => simp [J,ev]
  | succ k ih =>
    rw [J,J,star_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [ih,star_mul,Pi.star_apply]
    ring

lemma reflected_along (w : Direction) (k : ℕ) (V : Fin 3 → germs p) :
    alongC (star w) k V = star (alongC w k V) := by
  simp only [alongC,star_sum,star_mul,reflected_J,Pi.star_apply]
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma Fails.scale (h : Fails G w) (c : ℂ) : Fails G (c • w) := by
  intro i hi j hj k hk
  rw [detC_scale,h i hi j hj k hk,mul_zero]

lemma Fails.conjugate (h : Fails G w) : Fails G (star w) := by
  intro i hi j hj k hk
  have he := congrArg star (h i hi j hj k hk)
  simp only [detC,volumeC_formula,symbolC,reflected_along,star_sub,star_add,star_mul,star_zero] at he ⊢
  linear_combination he

lemma Fails.finite (h : Fails G w) (hw : Isotropic w) :
    ∃ z : ℂ, Fails G (direction (some z)) ∧ ∃ c : ℂ, c ≠ 0 ∧
      (w = c • direction (some z) ∨ w = c • star (direction (some z))) := by
  obtain ⟨s,c,hc,rfl⟩ := hw.chart
  have ht := h.scale c⁻¹
  rw [inv_smul_smul₀ hc] at ht
  cases s with
  | some z => exact ⟨z,ht,c,hc,Or.inl rfl⟩
  | none =>
    have he : direction (some (0:ℂ)) = (-1:ℂ) • star (direction none) :=
      funext fun i => ScalarJet.polar i
    refine ⟨0,he.symm ▸ ht.conjugate.scale (-1),-c,neg_ne_zero.mpr hc,Or.inr ?_⟩
    rw [he,star_smul,star_star,star_neg,star_one,smul_smul]
    simp

lemma axisC_star (G : Fin 3 → germs p) (w : Direction) :
    axisC G ⬝ᵥ star w = star (axisC G ⬝ᵥ w) :=
  reflected_along w 0 (Conic.tangent G)

lemma Valid.nonhorizontal {s : Sheet G} (h : Valid s) (hw : Isotropic w) (hf : Fails G w) :
    axisC G ⬝ᵥ w ≠ 0 := by
  obtain ⟨z,hz,c,hc,hv|hv⟩ := hf.finite hw
  · rw [hv,dotProduct_smul,smul_eq_mul]
    exact mul_ne_zero hc (h.edge _ hz)
  rw [hv,dotProduct_smul,smul_eq_mul,axisC_star]
  exact mul_ne_zero hc (by simpa using h.edge _ hz)

end Heat.Helmholtz.Invertible
