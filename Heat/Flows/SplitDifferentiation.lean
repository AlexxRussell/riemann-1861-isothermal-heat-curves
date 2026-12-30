module

public import Heat.Flows.SplitGood

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Split
open Quadratic Thermal Bivariate
open scoped ContDiff

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {I : Set ℝ} {U : Set V} {S : Set W}
    {F G : ℝ → V → ℝ} {t : ℝ} {z : V}


namespace Good

lemma direction (hf : Good U I F) (ho : IsOpen U) (hi : IsOpen I) (v : V) :
    Good U I (fun t x => fderiv ℝ (F t) x v) := by
  refine ⟨fun t ht x hx =>
    ((hf.spatial _ ht _ hx).fderiv.contDiffAt.clm_apply contDiffAt_const).analyticAt,?_⟩
  intro t ht z hz
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ (Function.uncurry F)) (t,z) :=
    (hf.joint t ht z hz).fderiv_right (by simp)
  apply (hd.clm_apply (contDiffAt_const (c := ((0,v) : ℝ × V)))).congr_of_eventuallyEq
  filter_upwards [(hi.prod ho).mem_nhds (show (t,z) ∈ I ×ˢ U from ⟨ht,hz⟩)] with p hp
  obtain ⟨s,y⟩ := p
  have hd' := ((hf.joint s hp.1 y hp.2).differentiableAt (by simp)).hasFDerivAt
  have he := (hd'.comp y (hasFDerivAt_prodMk_right s y)).fderiv
  change fderiv ℝ (F s) y v = _
  exact DFunLike.congr_fun he v

lemma dt (hf : Good U I F) (ht : t ∈ I) (hz : z ∈ U) :
    ContDiffAt ℝ ∞ (deriv (fun s => F s z)) t :=
  ((hf.time ht hz).fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).clm_apply
    (contDiffAt_const (c := (1:ℝ)))

lemma dx {J : Set ℝ} {A : ℝ → ℝ → ℝ} (ha : Good J I A) (ho : IsOpen J) (hi : IsOpen I) :
    Good J I (fun t => deriv (A t)) :=
  ha.direction ho hi 1

end Good

end Split
end Heat.Flows
