module

public import Heat.Weighted.Harmonic
public import Heat.Flows.Submersion
public import Heat.Flows.Rigidity

@[expose] public section

/-! The radial coordinate is a parameter on every regular fibre.
The two powers of its reciprocal give independent Gram variations. -/

noncomputable section
namespace Heat.Weighted
open Flows Real Matrix Set Filter
open scoped Topology


variable {p : Point} {B : Set Point}

lemma radius_det (hp : p ∈ upper) :
    gradient r p ⬝ᵥ (gradient H p ⨯₃ gradient s p) ≠ 0 := by
  let f (w : Point) := gradient r p ⬝ᵥ (w ⨯₃ gradient s p)
  have h := congrArg f (Hr_gradient hp)
  have e := congrArg f (T_gradient hp)
  unfold f at h e
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
    dotProduct_add,dotProduct_smul,smul_eq_mul,dot_self_cross,mul_zero,add_zero,zero_add] at h e
  intro hz
  rw [hz,mul_zero] at h
  rw [← h,mul_zero,grad_s hp,map_add,dotProduct_add,dot_cross_self] at e
  rw [grad_r hp,x_grad,z_grad,dot₃,cross_apply] at e
  simp only [Matrix.cons_val] at e
  have hy : 0 < p 1 := hp
  linarith only [e,div_pos hy (r_pos hp)]

theorem regular_Hs (hp : p ∈ upper) : regular H s p := by
  intro he
  apply radius_det hp
  rw [he,dotProduct_zero]

lemma radius_det_Q (hp : p ∈ upper) :
    gradient r p ⬝ᵥ (gradient H p ⨯₃ gradient Q p) ≠ 0 := by
  rw [grad_Q hp,map_add,map_smul,map_smul,cross_self,smul_zero,zero_add,
    dotProduct_smul,smul_eq_mul]
  exact mul_ne_zero (H_pos hp).ne' (radius_det hp)

theorem regular_HQ (hp : p ∈ upper) : regular H Q p := by
  intro he
  apply radius_det_Q hp
  rw [he,dotProduct_zero]

lemma same_pair {q : Point} (hp : p ∈ upper) (h : H q = H p) :
    Q q = Q p ↔ s q = s p := by
  rw [Q,Q,h,mul_right_inj' (H_pos hp).ne']

lemma same_fibres (hp : p ∈ upper) : fibre H Q B p = fibre H s B p := by
  ext q
  exact and_congr_right fun _ => and_congr_right fun h => same_pair hp h

def d (p : Point) : Point := ![1,s p,s p ^ 2]
def e (p : Point) : Point := ![0,-H p ^ 2,-2*s p*H p ^ 2]
def k (p : Point) : Point := ![0,0,2*H p ^ 2]

lemma variation_ne (hp : p ∈ upper) : d p ⨯₃ e p ≠ 0 := by
  intro he
  have h : (d p ⨯₃ e p) 2 = 0 := congrFun he 2
  rw [cross_apply] at h
  simp [d,e] at h
  exact (H_pos hp).ne' h

theorem gram_formula (hp : p ∈ upper) :
    gram H Q p = (1 / (2*r p^3)) • d p + (1 / (2*r p)) • e p + k p := by
  rw [gram,grad_Q hp]
  simp only [dotProduct_add,add_dotProduct,dotProduct_smul,smul_dotProduct,smul_eq_mul]
  rw [norm_H hp,norm_s hp,h_s hp,dotProduct_comm (gradient s p) (gradient H p),h_s hp]
  funext i
  fin_cases i <;> simp [d,e,k] <;> ring

lemma along_fibre (hB : B ⊆ upper) (hp : p ∈ B) {q : Point} (hq : q ∈ fibre H Q B p)
    (v : Point) :
    v ⬝ᵥ gram H Q q = 1/(2*r q^3) * (v ⬝ᵥ d p) +
      1/(2*r q) * (v ⬝ᵥ e p) + v ⬝ᵥ k p := by
  rw [gram_formula (hB hq.1),dotProduct_add,dotProduct_add,dotProduct_smul,
    dotProduct_smul,smul_eq_mul,smul_eq_mul]
  rw [same_fibres (hB hp)] at hq
  simp only [d,e,k,hq.2.1,hq.2.2]

lemma reciprocal_unique {a b c z : ℝ} (hz : 0 < z)
    (h : ∀ᶠ t in 𝓝 z, 1/(2*t^3)*a + 1/(2*t)*b + c = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have ht : ∀ᶠ t in 𝓝 z, a + b*t^2 + 2*c*t^3 = 0 := by
    filter_upwards [h,lt_mem_nhds hz] with t he hp
    have hne : t ≠ 0 := (show 0 < t from hp).ne'
    field_simp at he
    linarith only [he]
  have h₁ := deriv_zero_near (g := fun t => 2*b*t+6*c*t^2) (fun _ => by compute_derivative) ht
  have h₂ := deriv_zero_near (g := fun t => 2*b+12*c*t) (fun _ => by compute_derivative) h₁
  have h₃ := deriv_zero_near (g := fun _ => 12*c) (fun _ => by compute_derivative) h₂
  have hc : c = 0 := by linarith only [h₃.self_of_nhds]
  have hb : b = 0 := by simpa [hc] using h₂.self_of_nhds
  exact ⟨by simpa [hc,hb] using ht.self_of_nhds,hb,hc⟩

lemma normals (ho : IsOpen B) (hB : B ⊆ upper) (hp : p ∈ B) {v : Point}
    (h : ∀ q ∈ connectedComponentIn (fibre H Q B p) p, v ⬝ᵥ gram H Q q = v ⬝ᵥ gram H Q p) :
    v ⬝ᵥ d p = 0 ∧ v ⬝ᵥ e p = 0 := by
  have hu := hB hp
  obtain ⟨γ,_,_,hγ⟩ := local_parameter ho hp (smooth_H hu) (smooth_Q hu) (smooth_r hu)
    (radius_det_Q hu)
  have he : ∀ᶠ t in 𝓝 (r p), 1/(2*t^3)*(v ⬝ᵥ d p) + 1/(2*t)*(v ⬝ᵥ e p) +
      (v ⬝ᵥ k p - v ⬝ᵥ gram H Q p) = 0 := by
    filter_upwards [hγ] with t ht
    have hf := h _ ht.1
    rw [along_fibre hB hp (connectedComponentIn_subset _ _ ht.1),ht.2] at hf
    linear_combination hf
  obtain ⟨hd,he',_⟩ := reciprocal_unique (r_pos hu) he
  exact ⟨hd,he'⟩

/-- Rank three holds on both notions of fibre on every open subset of
the half-space, including the cross-section s = 0. -/
theorem rank_three (ho : IsOpen B) (hB : B ⊆ upper) (hp : p ∈ B) :
    arcRank H Q B p = 3 ∧ globalRank H Q B p = 3 := by
  have h₁ : 3 ≤ arcRank H Q B p :=
    three_le_of_normals (mem_connectedComponentIn (self_mem_fibre hp H Q))
      (variation_ne (hB hp)) (fun _ h => normals ho hB hp h)
  have h₂ : globalRank H Q B p ≤ 3 := by
    let v : Point := ![s p ^ 2,-2*s p,1]
    have hn : v ≠ 0 := fun he => one_ne_zero (show (1:ℝ) = 0 from congrFun he 2)
    have hd : v ⬝ᵥ d p = 0 := by rw [dot₃];simp [v,d]; ring
    have he : v ⬝ᵥ e p = 0 := by rw [dot₃];simp [v,e]
    apply rankOn_le_three (self_mem_fibre hp H Q) hn
    intro x hx
    rw [along_fibre hB hp hx,along_fibre hB hp (self_mem_fibre hp H Q),hd,he]
    ring
  have := arcRank_le_globalRank H Q B p
  omega

end Heat.Weighted
