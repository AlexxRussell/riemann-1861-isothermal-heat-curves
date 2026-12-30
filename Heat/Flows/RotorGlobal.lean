module

public import Heat.Flows.RotorSnapshot
public import Heat.Flows.Temporal

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


/-! The second global obstruction in Question 9.1. -/

namespace Rotor

def affine (r s c : ℝ) (x : Point) := r * a x + s * b x + c
def flow (r s c d : ℝ) (t : ℝ) (x : Point) := affine r s c x + d * exp (4*t) * R x

variable {B : Set Point} {I : Set ℝ} {u : ℝ → Scalar}

lemma affine_smooth (r s c : ℝ) : ContDiff ℝ 2 (affine r s c) := by
  unfold affine a b
  fun_prop

lemma affine_harmonic (r s c : ℝ) (x : Point) : laplacian (affine r s c) x = 0 := by
  unfold affine
  rw [lap_affine harmonic_a.1.contDiffAt harmonic_b.1.contDiffAt,harmonic_a.2,harmonic_b.2]
  ring

theorem flow_heat (r s c d : ℝ) : Caloric (flow r s c d) := by
  constructor
  · intro t
    exact (affine_smooth r s c).add (contDiff_const.mul eigen_R.1)
  intro t x
  have he : flow r s c d t = (fun p => 1 * affine r s c p + d * exp (4*t) * R p) := by
    funext p
    simp only [flow,one_mul]
  rw [he,lap_linear (affine_smooth r s c) eigen_R.1,affine_harmonic,eigen_R.2]
  unfold flow
  compute_derivative

theorem flow_basic (r s c d : ℝ) (t : ℝ) : basicOnArcs a b B (flow r s c d t) := by
  apply on_components
  intro x _ y _ he
  obtain ⟨ha,hb⟩ := pair_eq_iff.mp he
  unfold flow affine
  rw [ha,hb,same_R ha hb]

theorem classification (ho : IsOpen B) (hc : IsPreconnected B) (hn : B.Nonempty)
    (hi : IsOpen I) (ht : IsPreconnected I) (hn' : I.Nonempty) :
    CaloricOn B I u ∧ (∀ t ∈ I, basicOnArcs a b B (u t)) ↔
    ∃ r s c d : ℝ, ∀ t ∈ I, ∀ x ∈ B, u t x = flow r s c d t x := by
  constructor
  · rintro ⟨hu,hb⟩
    obtain ⟨p,hp⟩ := hn
    obtain ⟨t₀,ht₀⟩ := hn'
    have hs (t) (h : t ∈ I) := snapshot ho hc hp (fun x hx => (hu t h x hx).1)
      (hb _ h) (lap_basic hi hu hb h)
    obtain ⟨r,s,c,d,h⟩ := hs _ ht₀
    refine ⟨r,s,c,?_⟩
    apply propagate_single (v := affine r s c) ho hp (radius_pos p).ne' hi ht ht₀ hu
      (fun x _ => ⟨(affine_smooth r s c).contDiffAt,affine_harmonic _ _ _ _⟩) (eigen_R.onSet B)
    · intro t ht'
      obtain ⟨_,_,_,e,h'⟩ := hs t ht'
      exact ⟨4 * e,fun x hx => (h' _ hx).2⟩
    · exact ⟨d,fun x hx => (h _ hx).1⟩
  · rintro ⟨r,s,c,d,h⟩
    have he (t) (ht' : t ∈ I) (x) (hx : x ∈ B) : u t =ᶠ[𝓝 x] flow r s c d t := by
      filter_upwards [ho.mem_nhds hx] with y hy
      exact h t ht' y hy
    constructor
    · intro t ht' x hx
      have h' := flow_heat r s c d
      refine ⟨(h'.1 t).contDiffAt.congr_of_eventuallyEq (he _ ht' _ hx),?_⟩
      rw [lap_congr (he _ ht' _ hx)]
      apply (h'.2 _ _).congr_of_eventuallyEq
      filter_upwards [hi.mem_nhds ht'] with t' h''
      exact h _ h'' _ hx
    intro t ht' p hp x hx y hy
    rw [h t ht' _ (connectedComponentIn_subset _ _ hx).1,
      h t ht' _ (connectedComponentIn_subset _ _ hy).1]
    exact flow_basic r s c d t p hp x hx y hy


def axial (z : ℝ) : Point := ![0,0,z]

lemma axial_zero (r s : ℝ) :
    ∃ z : ℝ, axial z ∈ ball 0 2 ∧ r * cos z - s * sin z = r * sin z + s * cos z := by
  let f (z : ℝ) := (r * cos z - s * sin z) - (r * sin z + s * cos z)
  have hf : Continuous f := by unfold f; fun_prop
  have hle : -(π/2) ≤ π/2 := by linarith [pi_pos]
  have hl := left_mem_Icc.mpr hle
  have hr := right_mem_Icc.mpr hle
  have he : f (-(π/2)) = - f (π/2) := by simp [f]; ring
  have hz : 0 ∈ f '' Icc (-(π/2)) (π/2) := by
    rcases le_total 0 (f (π/2)) with h|h
    · exact isPreconnected_Icc.intermediate_value hl hr hf.continuousOn ⟨by linarith,h⟩
    · exact isPreconnected_Icc.intermediate_value hr hl hf.continuousOn ⟨h,by linarith⟩
  obtain ⟨z,hz,hz'⟩ := hz
  refine ⟨z,⟨by norm_num,?_⟩,sub_eq_zero.mp hz'⟩
  have hpi : π < 4 := by linarith [pi_lt_d2]
  have h₁ : -2 < z := by linarith [hz.1]
  have h₂ : z < 2 := by linarith [hz.2]
  simp only [Set.mem_ofPred_eq,axial,Matrix.cons_val,Pi.zero_apply,sub_zero]
  nlinarith

lemma flow_grad (r s c d t : ℝ) (p : Point) :
    gradient (flow r s c d t) p =
      (r • gradient a p + s • gradient b p) + (d * exp (4*t)) • gradient R p := by
  have h := grad_linear ((affine_smooth r s c).differentiable (by decide))
    (eigen_R.1.differentiable (by decide)) 1 (d * exp (4*t)) p
  simp only [one_mul,one_smul] at h
  unfold flow
  rw [h]
  unfold affine
  rw [grad_affine (harmonic_a.1.differentiable (by decide) p)
    (harmonic_b.1.differentiable (by decide) p)]

theorem no_spanning (hi : IsOpen I) (hc : IsPreconnected I) (hn : I.Nonempty)
    (hu : CaloricOn (ball 0 2) I u) (hb : ∀ t ∈ I, basicOnArcs a b (ball 0 2) (u t)) :
    ∃ x ∈ ball 0 2, ¬Spanning u I x := by
  obtain ⟨r,s,c,d,h⟩ := (classification (open_ball 0 2) (preconnected_ball 0 2)
    ⟨0,mem_ball (by norm_num)⟩ hi hc hn).mp ⟨hu,hb⟩
  obtain ⟨z,hz,he⟩ := axial_zero r s
  refine ⟨axial z,hz,no_span_line (g := ![1,1,0]) (by intro h; norm_num at h) ?_⟩
  intro t ht
  have hh : u t =ᶠ[𝓝 (axial z)] flow r s c d t := by
    filter_upwards [(open_ball 0 2).mem_nhds hz] with y hy
    exact h t ht y hy
  refine ⟨r * cos z - s * sin z + 2 * d * exp (4*t),?_⟩
  rw [grad_congr hh,flow_grad,da.grad,db.grad,dR.grad]
  funext i
  fin_cases i <;> simp [a,b,axial] <;> linarith only [he]

end Rotor
end Heat.Flows
