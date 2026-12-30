module

public import Heat.Helmholtz.RecoveryStamp

@[expose] public section

/-! Equality of the finite records recovers the three analytic germs, with four real numbers for the third profile. -/

noncomputable section
namespace Heat.Helmholtz.Recovery
open Flows Real Matrix Set Filter
open scoped Topology ContDiff

open Null (germs diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm
  zero_iff eq_iff)
open Line (evaluate evaluate_at grad grad_at pack cross_pack dot_pack vanish zero_jet diff_zero
  diff_sum grad_sub lap_diff)
open Umbilic (Vec walk walk_zero walk_add walk_sub walk_mul walk_const grad_mul grad_add
  H H_symm speed)

open Fiber (Ordinary NormalizedLine Submersion profileData FlowEquation)

variable {p : Point} {a b c d e f : Scalar} {C D P Q : Labels → Point}
  {W : Labels → Labels} {F G : Labels → ℝ} {μ ν σ : ℝ} {z : Labels}

variable {M : Law} {H : Patch M a b c σ p} {K : Patch M d e f σ p}

lemma germ_pair (hi : Raises H.model K.model) (he : K.model.stamp = H.model.stamp) :
    d =ᶠ[𝓝 p] a ∧ e =ᶠ[𝓝 p] b := by
  obtain ⟨ha,hb⟩ := unique H.system K.system hi (stamp_spatial he) (stamp_label he)
  exact ⟨(eq_iff K.ordinary.submersion.aa H.ordinary.submersion.aa).mp ha,
    (eq_iff K.ordinary.submersion.ab H.ordinary.submersion.ab).mp hb⟩

lemma offset0 (H : Patch M a b c σ p) :
    evaluate p (H.model.C 0 0) = H.C (pair a b p) 0 := by
  simp only [Patch.model,chart,table_at,evaluate_at]
  rfl

lemma offset1 (H : Patch M a b c σ p) :
    evaluate p (H.model.D 0 0) = H.C (pair a b p) 1 := by
  simp only [Patch.model,chart,table_at,evaluate_at]
  rfl

lemma offset_eq (he : K.model.stamp = H.model.stamp) :
    K.C (pair d e p) = H.C (pair a b p) := by
  have hh := stamp_label he
  have hC := hh.first 0 0 (by decide)
  have hD := hh.mixed 0 0 (by decide)
  simp only [Pi.sub_apply,zero_jet,map_sub,sub_eq_zero,offset0,offset1] at hC hD
  funext i
  fin_cases i
  · exact hC
  · exact hD
  exact K.ordinary.normalized.self_of_nhds.1.trans H.ordinary.normalized.self_of_nhds.1.symm

def Patch.profile (H : Patch M a b c σ p) := profileData H.C H.F (pair a b p)

def Patch.data (H : Patch M a b c σ p) := (H.model.stamp,H.profile)

lemma profile_match (ha : d =ᶠ[𝓝 p] a) (hb : e =ᶠ[𝓝 p] b)
    (he : K.C (pair d e p) = H.C (pair a b p)) (hh : K.profile = H.profile) :
    K.F =ᶠ[𝓝 (pair a b p)] H.F := by
  have hq : pair d e =ᶠ[𝓝 p] pair a b := by
    filter_upwards [ha,hb] with x hx hy
    simp only [pair,hx,hy]
  have h₀ := hq.eq_of_nhds
  have hK : AnalyticAt ℝ K.F (pair a b p) := h₀ ▸ K.analytic
  apply H.ordinary.pencil.unique hK H.analytic _ H.equation
  · unfold Patch.profile profileData at hh
    rw [he,h₀] at hh
    exact hh
  apply (H.ordinary.equivalence hK).mp
  have hk := (K.ordinary.equivalence K.analytic).mpr K.equation
  filter_upwards [hk,eventually_eventually_nhds.mpr hq] with y hy hy'
  have hp : K.F ∘ pair d e =ᶠ[𝓝 y] K.F ∘ pair a b :=
    hy'.mono fun _ h' => congrArg K.F h'
  rw [←Flows.lap_congr hp,hy,hy'.self_of_nhds]

theorem germ (hi : Raises H.model K.model) (he : K.data = H.data) :
    d =ᶠ[𝓝 p] a ∧ e =ᶠ[𝓝 p] b ∧ f =ᶠ[𝓝 p] c := by
  obtain ⟨hs,hp⟩ := Prod.mk.inj he
  obtain ⟨ha,hb⟩ := germ_pair (K:=K) hi hs
  have ht := profile_match ha hb (offset_eq (K:=K) (H:=H) hs) hp
  refine ⟨ha,hb,K.formula.trans ((?_ : K.F ∘ pair d e =ᶠ[𝓝 p] H.F ∘ pair a b).trans
    H.formula.symm)⟩
  filter_upwards [ha,hb,H.ordinary.submersion.pair_cont.eventually ht] with x hx hy hz
  simp only [Function.comp_apply,pair,hx,hy]
  exact hz

end Heat.Helmholtz.Recovery
