module

public import Heat.Flows.Glue
public import Heat.Flows.Isotropic

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


/-! Exact integration for a basic heat space with one nonstationary mode. -/

variable {B : Set Point} {I : Set ℝ} {u : ℝ → Scalar} {w v : Scalar} {p : Point}
    {μ t₀ : ℝ}

lemma exponential_ode {f : ℝ → ℝ} (ho : IsOpen I) (hc : IsPreconnected I) (ht : t₀ ∈ I)
    (h : ∀ t ∈ I, HasDerivAt f (μ * f t) t) :
    ∃ c : ℝ, ∀ t ∈ I, f t = c * exp (μ*t) := by
  have hd (t) (ht' : t ∈ I) : HasDerivAt (fun s => f s * exp (-μ*s)) 0 t := by
    have he : HasDerivAt (fun s => exp (-μ*s)) (-μ * exp (-μ*t)) t := by compute_derivative
    exact ((h t ht').fun_mul he).congr_deriv (by ring)
  refine ⟨f t₀ * exp (-μ*t₀),fun t ht' => ?_⟩
  have he := constant_on_interval ho hc hd t ht' t₀ ht
  rw [←he,mul_assoc,←exp_add,show -μ*t+μ*t=0 by ring,exp_zero,mul_one]

theorem propagate_single (ho : IsOpen B) (hp : p ∈ B) (hw : w p ≠ 0)
    (hi : IsOpen I) (hc : IsPreconnected I) (ht : t₀ ∈ I)
    (hu : CaloricOn B I u) (hv : ∀ x ∈ B, ContDiffAt ℝ 2 v x ∧ laplacian v x = 0)
    (he : EigenOn B w μ)
    (hl : ∀ t ∈ I, ∃ d, ∀ x ∈ B, laplacian (u t) x = d * w x)
    (h₀ : ∃ d, ∀ x ∈ B, u t₀ x = v x + d * w x) :
    ∃ c : ℝ, ∀ t ∈ I, ∀ x ∈ B, u t x = v x + c * exp (μ*t) * w x := by
  let f := fun t => (u t p - v p) / w p
  obtain ⟨d₀,hd₀⟩ := h₀
  have shape (t) (ht' : t ∈ I) (x) (hx : x ∈ B) : u t x = v x + f t * w x := by
    let g := fun s => u s x * w p - u s p * w x
    have hg (s) (hs : s ∈ I) : HasDerivAt g 0 s := by
      obtain ⟨d,hd⟩ := hl s hs
      exact ( ((hu s hs x hx).2.mul_const (w p)).fun_sub
        ((hu s hs p hp).2.mul_const (w x))).congr_deriv (by rw [hd _ hx,hd _ hp]; ring)
    have h := constant_on_interval hi hc hg t ht' t₀ ht
    unfold g at h
    rw [hd₀ _ hp,hd₀ _ hx] at h
    unfold f
    field_simp
    linear_combination h
  have derivf (t) (ht' : t ∈ I) : HasDerivAt f (μ * f t) t := by
    have Eq : u t =ᶠ[𝓝 p] (fun x => 1*v x + f t*w x + 0) := by
      filter_upwards [ho.mem_nhds hp] with x hx
      rw [shape t ht' _ hx,one_mul,add_zero]
    have hw' := he.1.contDiffAt (ho.mem_nhds hp)
    have h := lap_congr Eq
    rw [lap_affine (hv _ hp).1 hw',(hv _ hp).2,he.2 _ hp] at h
    exact (((hu t ht' p hp).2.sub_const (v p)).div_const (w p)).congr_deriv
      (by rw [h]; field_simp; ring)
  obtain ⟨c,hc'⟩ := exponential_ode hi hc ht derivf
  exact ⟨c,fun t ht' x hx => by rw [shape t ht' x hx,hc' _ ht']⟩

lemma no_span_line {g : Point} (hg : g ≠ 0)
    (h : ∀ t ∈ I, ∃ c : ℝ, gradient (u t) p = c • g) : ¬Spanning u I p := by
  have hsub : Submodule.span ℝ ((fun t => gradient (u t) p) '' I) ≤
      Submodule.span ℝ {g} := by
    rw [Submodule.span_le]
    rintro _ ⟨t,ht,rfl⟩
    obtain ⟨c,hc⟩ := h _ ht
    exact Submodule.mem_span_singleton.mpr ⟨c,hc.symm⟩
  have hle := Submodule.finrank_mono hsub
  rw [finrank_span_singleton hg] at hle
  intro he
  unfold Spanning at he
  omega

end Heat.Flows
