module

public import Heat.Weighted.Hessian

@[expose] public section

/-! The Euler intercept can be read from the spatial first jet.
This gives one additive constant on the whole connected domain. -/

noncomputable section
namespace Heat.Weighted
open Flows Real Matrix Set Filter
open scoped Topology


variable {B : Set Point} {p : Point} {u : Scalar} {F : Labels → ℝ} {c : ℝ}

def offset (u : Scalar) (p : Point) :=
  let n := gradient H p ⨯₃ gradient s p
  u p - H p * (((gradient u p ⨯₃ gradient s p) ⬝ᵥ n) / (n ⬝ᵥ n))

lemma offset_form (hp : p ∈ upper) {a b : ℝ}
    (hg : gradient u p = a • gradient H p + b • gradient Q p) :
    offset u p = u p - H p * (a + b*s p) := by
  let n := gradient H p ⨯₃ gradient s p
  have hn : n ⬝ᵥ n ≠ 0 := mt dotProduct_self_eq_zero.mp (regular_Hs hp)
  have hc : gradient u p ⨯₃ gradient s p = (a+b*s p) • n := by
    rw [hg,grad_Q hp]
    simp only [map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,
      cross_self,smul_zero,add_zero,smul_smul,n,add_smul]
  change u p - H p * (((gradient u p ⨯₃ gradient s p) ⬝ᵥ n) / (n ⬝ᵥ n)) = _
  rw [hc,smul_dotProduct,smul_eq_mul,mul_div_cancel_right₀ _ hn]

lemma offset_chart (hp : p ∈ upper) (hf : ContDiffAt ℝ 2 F (pair H Q p))
    (he : u =ᶠ[𝓝 p] F ∘ pair H Q) :
    offset u p = intercept F (pair H Q p) := by
  have hg := (grad_congr he).trans (grad_chain
    ((smooth_H hp).differentiableAt (by decide))
    ((smooth_Q hp).differentiableAt (by decide)) (hf.differentiableAt (by decide)))
  rw [offset_form hp hg,he.self_of_nhds,Function.comp_apply,intercept]
  simp only [pair,linear_eval,Q]
  ring

theorem offset_constant (ho : IsOpen B) (hc : IsPreconnected B) (hB : B ⊆ upper)
    (hn : B.Nonempty) (hu : ∀ x ∈ B, ContDiffAt ℝ 2 u x)
    (hb : basicOnArcs H Q B u) (hl : basicOnArcs H Q B (laplacian u)) :
    ∃ c, ∀ x ∈ B, offset u x = c := by
  obtain ⟨x,hx⟩ := hn
  have hlocal (p : Point) (hp : p ∈ B) : ∃ c, offset u =ᶠ[𝓝 p] (fun _ => c) := by
    have ha := hB hp
    obtain ⟨F,hf,he⟩ := local_profile ho hp (smooth_H ha) (smooth_Q ha) (regular_HQ ha)
      (hu p hp) hb
    have ht := pair_continuous (smooth_H ha).continuousAt (smooth_Q ha).continuousAt
    have hE := euler_chart ho hB hp hf he hl
    refine ⟨intercept F (pair H Q p),?_⟩
    filter_upwards [ho.mem_nhds hp,ht.eventually (hf.eventually (by decide)),ht.eventually hE,
      eventually_eventually_nhds.mpr he] with q hq hf' hE' he'
    exact (offset_chart (hB hq) hf' he').trans hE'
  obtain ⟨c,hc'⟩ := glue (u := offset u) (g := fun c _ => c) hc hx hlocal
    (fun _ _ _ _ h => h.self_of_nhds)
  exact ⟨c,fun x hx => (hc' _ hx).self_of_nhds⟩

def ray (z t : ℝ) : Labels := ![t,t*z]

lemma ray_self (x : Point) : ray (s x) (H x) = pair H Q x := rfl

lemma ray_deriv (z t : ℝ) : HasDerivAt (ray z) ![1,z] t := by
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · exact hasDerivAt_id' t
  · exact ((hasDerivAt_id' t).mul_const z).congr_deriv (one_mul z)

lemma ray_quotient {z t : ℝ} (ht : 0 < t) (hf : ContDiffAt ℝ 2 F (ray z t))
    (he : intercept F (ray z t) = c) :
    HasDerivAt (fun τ => (F (ray z τ)-c)/τ) 0 t := by
  have hd := (hf.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt t (ray_deriv z t)
  have hq : ray z t = t • (![1,z] : Labels) := by
    funext i
    fin_cases i <;> simp [ray]
  have heq (L : Labels →L[ℝ] ℝ) : L (ray z t) = t * L ![1,z] := by
    rw [hq,map_smul,smul_eq_mul]
  rw [intercept,heq] at he
  refine ((hd.sub_const c).div (hasDerivAt_id' t) ht.ne').congr_deriv ?_
  rw [Function.comp_apply]
  apply div_eq_zero_iff.mpr
  left
  linear_combination -he

lemma ray_value (hp : p ∈ upper) (hf : ContDiffAt ℝ 2 F (pair H Q p))
    (he : ∀ᶠ q in 𝓝 (pair H Q p), intercept F q = c) :
    ∀ᶠ t in 𝓝 (H p), (F (ray (s p) t)-c)/t = (F (pair H Q p)-c)/H p := by
  have hr : Tendsto (ray (s p)) (𝓝 (H p)) (𝓝 (pair H Q p)) :=
    (ray_deriv (s p) (H p)).continuousAt.tendsto
  let g (t : ℝ) := (F (ray (s p) t)-c)/t
  have hd : ∀ᶠ t in 𝓝 (H p), HasDerivAt g 0 t := by
    filter_upwards [hr.eventually (hf.eventually (by decide)),hr.eventually he,
      lt_mem_nhds (H_pos hp)] with t ht he' ht'
    exact ray_quotient ht' ht he'
  obtain ⟨l,r,hp',hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hd
  filter_upwards [Ioo_mem_nhds hp'.1 hp'.2] with t ht
  exact constant_on_interval (f := g) isOpen_Ioo isPreconnected_Ioo
    (fun _ hx => hsub hx) t ht (H p) hp'

def scaled (u : Scalar) (c : ℝ) (p : Point) := (u p-c)/H p

theorem scaled_local (ho : IsOpen B) (hB : B ⊆ upper) (hp : p ∈ B)
    (hu : ContDiffAt ℝ 2 u p) (hb : basicOnArcs H Q B u)
    (hl : basicOnArcs H Q B (laplacian u)) (hc : offset u p = c) :
    ∀ᶠ x in 𝓝 p, s x = s p → scaled u c x = scaled u c p := by
  have ha := hB hp
  obtain ⟨F,hf,he⟩ := local_profile ho hp (smooth_H ha) (smooth_Q ha) (regular_HQ ha) hu hb
  have hE := euler_chart ho hB hp hf he hl
  rw [← offset_chart ha hf he,hc] at hE
  have hv := ray_value ha hf hE
  filter_upwards [he,(smooth_H ha).continuousAt.eventually hv] with x hx hx'
  intro hs
  rw [← hs,ray_self] at hx'
  rw [scaled,scaled,hx,he.self_of_nhds]
  exact hx'

end Heat.Weighted
