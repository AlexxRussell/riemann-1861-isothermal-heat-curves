module

public import Heat.Flows.Rotor
public import Heat.Flows.Glue
public import Heat.Flows.Isotropic

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


/-! The rotating example. Isotropy holds on a neighbourhood in the label
plane even when a temperature is constant only on connected components.
This yields the global classification without a spatial analyticity hypothesis. -/

namespace Rotor

variable {B : Set Point} {p : Point} {u : Scalar} {F : Labels → ℝ}

lemma lap_profile (hf : ContDiffAt ℝ 2 F (pair a b p))
    (he : u =ᶠ[𝓝 p] F ∘ pair a b) :
    laplacian u p = normal F (pair a b p) ⬝ᵥ gram a b p := by
  rw [lap_congr he,lap_chain harmonic_a.1.contDiffAt harmonic_b.1.contDiffAt hf]
  have hd : drift a b p = 0 := by
    funext i
    fin_cases i <;> simp [drift,pair,harmonic_a.2,harmonic_b.2]
  rw [hd,map_zero,add_zero]

lemma normal_at (ho : IsOpen B) (hp : p ∈ B)
    (hf : ContDiffAt ℝ 2 F (pair a b p)) (he : u =ᶠ[𝓝 p] F ∘ pair a b)
    (hb : basicOnArcs a b B (laplacian u)) :
    normal F (pair a b p) 0 = normal F (pair a b p) 2 ∧
    normal F (pair a b p) 1 = 0 := by
  have hm := curve_in_arc ho hp (path_self p) (path_cont p) (path_fibre p)
  have ht : Tendsto (path p) (𝓝 (p 2)) (𝓝 p) := by
    simpa only [path_self] using (path_cont p).self_of_nhds.tendsto
  apply wave_normal
  filter_upwards [hm,ht.eventually (eventually_eventually_nhds.mpr he)] with t ht' he'
  have hq : pair a b (path p t) = pair a b p :=
    pair_eq_iff.mpr (connectedComponentIn_subset _ _ ht').2
  have hl := lap_profile (p := path p t) (F := F) (u := u) (by rwa [hq]) he'
  rw [hq] at hl
  rw [← hl,← lap_profile hf he]
  exact hb _ hp _ ht' _ (mem_connectedComponentIn (self_mem_fibre hp _ _))

lemma lap_at (ho : IsOpen B) (hp : p ∈ B)
    (hf : ContDiffAt ℝ 2 F (pair a b p)) (he : u =ᶠ[𝓝 p] F ∘ pair a b)
    (hb : basicOnArcs a b B (laplacian u)) :
    laplacian u p = 2 * normal F (pair a b p) 0 * R p := by
  have hn := normal_at ho hp hf he hb
  rw [lap_profile hf he,dot₃,← hn.1,hn.2]
  linear_combination normal F (pair a b p) 0 * gram_trace p

lemma normal_near (ho : IsOpen B) (hp : p ∈ B)
    (hf : ContDiffAt ℝ 2 F (pair a b p)) (he : u =ᶠ[𝓝 p] F ∘ pair a b)
    (hb : basicOnArcs a b B (laplacian u)) :
    ∀ᶠ q in 𝓝 (pair a b p), normal F q 0 = normal F q 2 ∧ normal F q 1 = 0 := by
  obtain ⟨σ,hσ,hs,hq,_⟩ := arc_section ho hp harmonic_a.1.contDiffAt
    harmonic_b.1.contDiffAt (regularity p)
  have ht : Tendsto σ (𝓝 (pair a b p)) (𝓝 p) := by
    simpa only [hσ] using hs.continuousAt.tendsto
  filter_upwards [hq,hf.eventually (by decide),ht (ho.mem_nhds hp),
    ht.eventually (eventually_eventually_nhds.mpr he)] with q hq' hf' hp' he'
  have h := normal_at (F := F) (u := u) ho hp' (by rwa [hq']) he' hb
  rwa [hq'] at h

lemma local_ratio (ho : IsOpen B) (hp : p ∈ B)
    (hu : ContDiffAt ℝ 2 u p) (ha : basicOnArcs a b B u)
    (hb : basicOnArcs a b B (laplacian u)) :
    ∃ c : ℝ, ∀ᶠ x in 𝓝 p, laplacian u x = 4 * c * R x := by
  obtain ⟨F,hf,he⟩ := local_profile ho hp harmonic_a.1.contDiffAt
    harmonic_b.1.contDiffAt (regularity p) hu ha
  have hn := scalar_hess_locally_constant hf (normal_near ho hp hf he hb)
  have hc := pair_continuous (harmonic_a.1.continuous.continuousAt (x := p))
    harmonic_b.1.continuous.continuousAt
  refine ⟨normal F (pair a b p) 0 / 2,?_⟩
  filter_upwards [ho.mem_nhds hp,eventually_eventually_nhds.mpr he,
    hc.eventually (hf.eventually (by decide)),hc.eventually hn] with x hx he' hf' hn'
  rw [lap_at ho hx hf' he' hb,hn']
  ring


theorem harmonic_rigidity (ho : IsOpen B) (hc : IsPreconnected B) (hp : p ∈ B)
    (hu : ∀ x ∈ B, ContDiffAt ℝ 2 u x) (ha : basicOnArcs a b B u)
    (hz : ∀ x ∈ B, laplacian u x = 0) :
    ∃ r s c : ℝ, ∀ x ∈ B, u x = r * a x + s * b x + c := by
  have hb : basicOnArcs a b B (laplacian u) := by
    apply on_components
    intro x hx y hy _
    rw [hz _ hx,hz _ hy]
  apply glue_affine (a := a) (b := b) hc hp
    (fun x _ => harmonic_a.1.differentiable (by decide) x)
    (fun x _ => harmonic_b.1.differentiable (by decide) x) (fun x _ => regularity x)
  intro x hx
  obtain ⟨F,hf,he⟩ := local_profile ho hx harmonic_a.1.contDiffAt
    harmonic_b.1.contDiffAt (regularity x) (hu x hx) ha
  apply local_affine harmonic_a.1.contDiffAt harmonic_b.1.contDiffAt hf he
  have hq := pair_continuous (harmonic_a.1.continuous.continuousAt (x := x))
    harmonic_b.1.continuous.continuousAt
  filter_upwards [ho.mem_nhds hx,eventually_eventually_nhds.mpr he,
    hq.eventually (hf.eventually (by decide))] with y hy he' hf'
  have hn := normal_at ho hy hf' he' hb
  have hl := lap_at ho hy hf' he' hb
  rw [hz _ hy] at hl
  have hh := (mul_eq_zero.mp hl.symm).resolve_right (radius_pos y).ne'
  have hz' := (mul_eq_zero.mp hh).resolve_left (by norm_num)
  apply (hess_zero_iff hf').mp
  funext i
  fin_cases i
  · exact hz'
  · exact hn.2
  · exact hn.1.symm.trans hz'

theorem snapshot (ho : IsOpen B) (hc : IsPreconnected B) (hp : p ∈ B)
    (hu : ∀ x ∈ B, ContDiffAt ℝ 2 u x) (ha : basicOnArcs a b B u)
    (hb : basicOnArcs a b B (laplacian u)) :
    ∃ r s c d : ℝ, ∀ x ∈ B, u x = r * a x + s * b x + c + d * R x ∧
      laplacian u x = 4 * d * R x := by
  let g (c : ℝ) (x : Point) := 4 * c * R x
  have hl (x) (hx : x ∈ B) : ∃ c, laplacian u =ᶠ[𝓝 x] g c :=
    local_ratio ho hx (hu x hx) ha hb
  have huni (x) (_ : x ∈ B) (c d) (h : g c =ᶠ[𝓝 x] g d) : c = d :=
    mul_left_cancel₀ (by norm_num : (4 : ℝ) ≠ 0)
      (mul_right_cancel₀ (radius_pos x).ne' (show 4 * c * R x = 4 * d * R x from h.self_of_nhds))
  obtain ⟨d,hd⟩ := glue hc hp hl huni
  let v : Scalar := fun x => 1 * u x + (-d) * R x + 0
  have hv (x) (hx : x ∈ B) : ContDiffAt ℝ 2 v x :=
    ((contDiffAt_const.mul (hu _ hx)).add (contDiffAt_const.mul eigen_R.1.contDiffAt)).add
      contDiffAt_const
  have hbasic : basicOnArcs a b B v := by
    intro x hx y hy z hz
    obtain ⟨_,hy₁,hy₂⟩ := connectedComponentIn_subset _ _ hy
    obtain ⟨_,hz₁,hz₂⟩ := connectedComponentIn_subset _ _ hz
    unfold v
    rw [ha _ hx _ hy _ hz,same_R hy₁ hy₂,same_R hz₁ hz₂]
  have hz (x) (hx : x ∈ B) : laplacian v x = 0 := by
    have hd' : laplacian u x = 4 * d * R x := (hd _ hx).self_of_nhds
    unfold v
    rw [lap_affine (hu _ hx) eigen_R.1.contDiffAt,hd',eigen_R.2]
    ring
  obtain ⟨r,s,c,hf⟩ := harmonic_rigidity ho hc hp hv hbasic hz
  refine ⟨r,s,c,d,fun x hx => ⟨?_,(hd _ hx).self_of_nhds⟩⟩
  have he := hf _ hx
  unfold v at he
  linear_combination he

end Rotor
end Heat.Flows
