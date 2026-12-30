module

public import Heat.Flows.Affine

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


variable {a b c : Scalar} {p : Point} {B : Set Point} {F : Labels → ℝ}

lemma along_coordinate {P : Point → Prop} (hp : ∀ᶠ x in 𝓝 p, P x) (i : Fin 3) :
    ∀ᶠ t in 𝓝 (p i), P (Function.update p i t) := by
  have ht : Tendsto (Function.update p i) (𝓝 (p i)) (𝓝 p) := by
    simpa only [Function.update_eq_self] using
      (hasDerivAt_update p i (p i)).continuousAt.tendsto
  exact ht.eventually hp

lemma coord_congr (h : a =ᶠ[𝓝 p] b) (i : Fin 3) :
    coordinate i a p = coordinate i b p :=
  Filter.EventuallyEq.deriv_eq (along_coordinate h i)

lemma grad_congr (h : a =ᶠ[𝓝 p] b) : gradient a p = gradient b p :=
  funext (coord_congr h)

lemma lap_congr (h : a =ᶠ[𝓝 p] b) : laplacian a p = laplacian b p := by
  have he (i : Fin 3) : coordinate i a =ᶠ[𝓝 p] coordinate i b := by
    filter_upwards [eventually_eventually_nhds.mpr h] with x hx
    exact coord_congr hx i
  simp only [laplacian,Pi.add_apply,coord_congr (he 0),coord_congr (he 1),coord_congr (he 2)]

lemma coord_affine (ha : DifferentiableAt ℝ a p) (hb : DifferentiableAt ℝ b p)
    (r s c : ℝ) (i : Fin 3) :
    coordinate i (fun x => r * a x + s * b x + c) p =
      r * coordinate i a p + s * coordinate i b p := by
  exact ((((partial_at' ha i).const_mul r).fun_add
    ((partial_at' hb i).const_mul s)).add_const c).deriv

lemma grad_affine (ha : DifferentiableAt ℝ a p) (hb : DifferentiableAt ℝ b p)
    (r s c : ℝ) :
    gradient (fun x => r * a x + s * b x + c) p =
      r • gradient a p + s • gradient b p :=
  funext fun i => coord_affine ha hb r s c i

lemma lap_affine (ha : ContDiffAt ℝ 2 a p) (hb : ContDiffAt ℝ 2 b p)
    (r s c : ℝ) :
    laplacian (fun x => r * a x + s * b x + c) p =
      r * laplacian a p + s * laplacian b p := by
  have he (i : Fin 3) : coordinate i (fun x => r * a x + s * b x + c) =ᶠ[𝓝 p]
      fun x => r * coordinate i a x + s * coordinate i b x := by
    filter_upwards [ha.eventually (by decide),hb.eventually (by decide)] with x hx hy
    exact coord_affine (hx.differentiableAt (by decide)) (hy.differentiableAt (by decide)) r s c i
  have h₂ (i : Fin 3) :
      coordinate i (coordinate i (fun x => r * a x + s * b x + c)) p =
      r * coordinate i (coordinate i a) p + s * coordinate i (coordinate i b) p := by
    rw [coord_congr (he i)]
    simpa only [add_zero] using
      coord_affine (partial_at_diff ha i) (partial_at_diff hb i) r s 0 i
  simp only [laplacian,Pi.add_apply,h₂]
  ring

/-- A regular pair assumes no affine relation on any neighbourhood. -/
theorem affine_independent (ha : DifferentiableAt ℝ a p) (hb : DifferentiableAt ℝ b p)
    (h : regular a b p) {r s c : ℝ} (he : ∀ᶠ x in 𝓝 p, r * a x + s * b x + c = 0) :
    r = 0 ∧ s = 0 ∧ c = 0 := by
  have hg := grad_congr (a := fun x => r * a x + s * b x + c) (b := fun _ => 0) he
  have hz : gradient (fun _ => 0) p = 0 := by funext i; simp [gradient,coordinate]
  rw [grad_affine ha hb,hz] at hg
  obtain ⟨hr,hs⟩ := LinearIndependent.pair_iff.mp
    (crossProduct_ne_zero_iff_linearIndependent.mp h) r s hg
  exact ⟨hr,hs,by simpa [hr,hs] using he.self_of_nhds⟩

lemma pair_eq_iff {x y : Point} :
    pair a b x = pair a b y ↔ a x = a y ∧ b x = b y := by
  constructor
  · intro h
    exact ⟨congrFun h 0,congrFun h 1⟩
  · rintro ⟨ha,hb⟩
    rw [pair,pair,ha,hb]

lemma drift_of_eigen {r s : ℝ} (ha : EigenOn B a r) (hb : EigenOn B b s) :
    basicOnArcs a b B (drift a b) := by
  apply on_components
  intro x hx y hy he
  obtain ⟨he₁,he₂⟩ := pair_eq_iff.mp he
  simp only [drift,pair,ha.2 x hx,hb.2 x hx,ha.2 y hy,hb.2 y hy,he₁,he₂]

/-- If the third eigenmode factors through a pair with dense rank four,
its distinct eigenvalue forces it to be constant. -/
theorem third_constant_of_four {r s t : ℝ} (h : Triple B a b c r s t)
    (ho : IsOpen B) (hc : IsPreconnected B) (hp : p ∈ B) (hreg : regular a b p)
    (hf : ∀ x ∈ B, ContDiffAt ℝ 2 F (pair a b x))
    (he : EqOn c (F ∘ pair a b) B)
    (hr : B ⊆ closure {x | x ∈ B ∧ arcRank a b B x = 4}) :
    ∃ k : ℝ, (∀ x ∈ B, c x = k) ∧ t * k = 0 := by
  have ha (x) (hx : x ∈ B) := h.first.1.contDiffAt (ho.mem_nhds hx)
  have hb (x) (hx : x ∈ B) := h.second.1.contDiffAt (ho.mem_nhds hx)
  have hd (x) (hx : x ∈ B) : laplacian (F ∘ pair a b) x = t * F (pair a b x) := by
    rw [← lap_congr (he.eventuallyEq_of_mem (ho.mem_nhds hx)),h.third.2 x hx,he hx]
    rfl
  have hu : basicOnArcs a b B (laplacian (F ∘ pair a b)) := by
    apply on_components
    intro x hx y hy heq
    rw [hd x hx,hd y hy,heq]
  obtain ⟨u,v,w,haff⟩ := affine_of_rank_four ho hc ha hb hf (drift_of_eigen h.first h.second) hu hr
  have hg : EqOn c (fun x => u*a x + v*b x + w) B := fun x hx => (he hx).trans (haff x hx)
  have hrel : ∀ᶠ x in 𝓝 p, (u*(r-t))*a x + (v*(s-t))*b x + (-t*w) = 0 := by
    filter_upwards [ho.mem_nhds hp] with x hx
    have hL := lap_congr (hg.eventuallyEq_of_mem (ho.mem_nhds hx))
    rw [lap_affine (ha x hx) (hb x hx),h.first.2 x hx,h.second.2 x hx,
      h.third.2 x hx,hg hx] at hL
    dsimp only at hL
    linear_combination -hL
  obtain ⟨h₁,h₂,h₃⟩ := affine_independent ((ha p hp).differentiableAt (by decide))
    ((hb p hp).differentiableAt (by decide)) hreg hrel
  have hu0 := (mul_eq_zero.mp h₁).resolve_right (sub_ne_zero.mpr h.distinct.2.1)
  have hv0 := (mul_eq_zero.mp h₂).resolve_right (sub_ne_zero.mpr h.distinct.2.2)
  exact ⟨w,fun x hx => by simpa [hu0,hv0] using hg hx,by simpa using h₃⟩

/-- Consequently a nonconstant third mode rules out generic rank four.
This is the rank bound on any connected chart with a regular first pair. -/
theorem triple_lower_rank {r s t : ℝ} (h : Triple B a b c r s t)
    (ho : IsOpen B) (hc : IsPreconnected B) (hp : p ∈ B) (hreg : regular a b p)
    (hf : ∀ x ∈ B, ContDiffAt ℝ 2 F (pair a b x)) (he : EqOn c (F ∘ pair a b) B)
    (hn : ¬ ∃ k : ℝ, ∀ x ∈ B, c x = k) :
    ∃ U : Set Point, IsOpen U ∧ U.Nonempty ∧ U ⊆ B ∧
      ∀ x ∈ U, arcRank a b B x ≤ 3 := by
  let S := {x | x ∈ B ∧ arcRank a b B x = 4}
  have hnot : ¬B ⊆ closure S := by
    intro hs
    obtain ⟨k,hk,_⟩ := third_constant_of_four h ho hc hp hreg hf he hs
    exact hn ⟨k,hk⟩
  obtain ⟨x,hx,hx'⟩ := Set.not_subset.mp hnot
  refine ⟨B \ closure S,ho.sdiff isClosed_closure,⟨x,hx,hx'⟩,sdiff_subset,?_⟩
  rintro y ⟨hy,hy'⟩
  have hne : arcRank a b B y ≠ 4 := fun hh => hy' (subset_closure (show y ∈ S from ⟨hy,hh⟩))
  have hle : arcRank a b B y ≤ 4 := rankOn_le_four _ _ _
  omega

end Heat.Flows
