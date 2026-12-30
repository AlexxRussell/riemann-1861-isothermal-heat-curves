module

public import Heat.Helmholtz.DistanceRank

@[expose] public section

/-! Exact constant-mode rank-three construction from a single distance profile and an arbitrary transverse eigenfunction. -/

noncomputable section
namespace Heat.Helmholtz
open Flows Matrix Set Filter
open scoped Topology ContDiff

variable {B : Set Point} {a b c : Scalar} {μ ν σ d z : ℝ}
  {p : Point} {A : Support} {F : ℝ → ℝ}

structure DistancePair (B : Set Point) (a b : Scalar) (μ ν : ℝ)
    (A : Support) (F : ℝ → ℝ) : Prop where
  label : DistanceLabel B A 0
  profile : RadialProfile B a μ A 0 F
  mode : EigenOn B b ν
  monotone : ∀ r ∈ A.dist 0 '' B, deriv F r ≠ 0
  transverse : ∀ x ∈ B, regular (A.dist 0) b x
  variation : HasNonzero B (wedge a b)

lemma DistancePair.regular (h : DistancePair B a b μ ν A F) (ho : IsOpen B)
    (hx : p ∈ B) : Flows.regular a b p := by
  unfold Flows.regular
  rw [h.label.gradient_formula ho hx h.profile,map_smul,LinearMap.smul_apply]
  exact smul_ne_zero (h.monotone _ (mem_image_of_mem _ hx)) (h.transverse p hx)

lemma distance_pair (ho : IsOpen B) (hc : IsPreconnected B) (hn : B.Nonempty)
    (ht : Triple B a b c μ ν σ) (hz : Constant B c) (hr : pairRank B a b = 3)
    (hd : ¬ Active B a (speedSq a)) : ∃ A F, DistancePair B a b μ ν A F := by
  have he := (constant_mode ht ho hn hz).2
  have hh : ∀ x ∈ B, gradient a x ≠ 0 :=
    fun x hx h => he x hx (by rw [h,map_zero,LinearMap.zero_apply])
  obtain ⟨A,F,hA,hF,hf⟩ := (transnormal_distance_iff ho hc hn).mp ⟨ht.first,hh,hd⟩
  refine ⟨A,F,hA,hF,ht.second,hf,?_,(Fiber.rank_three_data hr).2⟩
  intro x hx h
  exact he x hx (by
    rw [hA.gradient_formula ho hx hF,map_smul,LinearMap.smul_apply,h,smul_zero])

theorem distance_pair_iff (ho : IsOpen B) (hc : IsPreconnected B) (hn : B.Nonempty)
    (hs : μ ≠ ν ∧ μ ≠ σ ∧ ν ≠ σ) (hz : ∀ x ∈ B, c x = d) :
    Triple B a b c μ ν σ ∧ pairRank B a b = 3 ∧ ¬ Active B a (speedSq a) ↔
      σ*d = 0 ∧ ∃ A F, DistancePair B a b μ ν A F := by
  constructor
  · rintro ⟨ht,hr,h⟩
    obtain ⟨k,hk,hc'⟩ := (constant_mode ht ho hn ⟨d,hz⟩).1
    obtain ⟨x,hx⟩ := hn
    rw [←hk _ hx,hz _ hx] at hc'
    exact ⟨hc',distance_pair ho hc ⟨x,hx⟩ ht ⟨d,hz⟩ hr h⟩
  rintro ⟨hz',A,F,h⟩
  have ha := h.label.eigen ho h.profile
  have hd := h.label.transnormal ho h.profile
  have he (x) (hx : x ∈ B) : c =ᶠ[𝓝 x] (fun _ => d) := (ho.eventually_mem hx).mono hz
  have hv : ¬ HasNonzero B (volume a b) := fun ⟨_,hx,hh⟩ =>
    hh (transnormal_volume ho ha h.mode (fun _ hy => h.regular ho hy) hd hx)
  refine ⟨⟨hs,ha,h.mode,?_,?_⟩,?_,hd⟩
  · constructor
    · intro x hx
      exact (show AnalyticAt ℝ (fun _ : Point => d) x from analyticAt_const).congr
        (he x hx).symm |>.contDiffAt.contDiffWithinAt
    intro x hx
    rw [lap_congr (he x hx),hz _ hx,hz']
    simp [laplacian,coordinate]
  · intro x hx
    apply plane_of_regular (h.regular ho hx) (r:=0) (s:=0)
    rw [grad_congr (he x hx)]
    funext i
    simp [gradient,coordinate]
  rw [pairRank,ite_eq_right hv,ite_eq_left h.variation]

end Heat.Helmholtz
