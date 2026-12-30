module

public import Heat.Helmholtz.UmbilicReal

@[expose] public section

/-! Umbilicity on an open patch gives an analytic scalar coefficient. -/

noncomputable section
namespace Heat.Helmholtz.Umbilic
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line (pack grad_at grad_sub cross_pack dot_pack evaluate evaluate_at)
open Conic (RegularGerm inverse_of_value parallel_grad parallel_pair)


variable {p : Point} {m : Scalar} {T X Y : Vec p}

lemma packed_tangent {X : Point → Point} (hm : AnalyticAt ℝ m p) (hx : AnalyticAt ℝ X p)
    (h : pack hx ⬝ᵥ Line.grad (Null.atPoint hm) = 0) :
    ∀ᶠ x in 𝓝 p, X x ⬝ᵥ gradient m x = 0 := by
  rw [grad_at,dot_pack,zero_iff] at h
  exact h

lemma dense_relation {P : Point → Prop} {f g : Scalar}
    (hf : AnalyticAt ℝ f p) (hg : AnalyticAt ℝ g p)
    (hu : ∀ᶠ x in 𝓝 p, ¬ (∀ᶠ y in 𝓝 x, ¬ P y))
    (he : ∀ᶠ y in 𝓝 p, P y → f y = g y) : f =ᶠ[𝓝 p] g := by
  filter_upwards [hf.eventually_analyticAt,hg.eventually_analyticAt,hu,
    eventually_eventually_nhds.mpr he] with x hf hg hu he
  by_contra hz
  apply hu
  filter_upwards [he,(hf.sub hg).continuousAt.eventually_ne (sub_ne_zero.mpr hz)] with y he hy
  exact fun hp => hy (sub_eq_zero.mpr (he hp))

lemma real_relation (hm : AnalyticAt ℝ m p) (hn : gradient m p ≠ 0)
    (hu : ∀ᶠ x in 𝓝 p, ¬ (∀ᶠ y in 𝓝 x, Conic.Nonumbilic m y))
    (ht : T ⬝ᵥ Line.grad (Null.atPoint hm) = 0)
    (hx : X ⬝ᵥ Line.grad (Null.atPoint hm) = 0)
    (hy : Y ⬝ᵥ Line.grad (Null.atPoint hm) = 0) :
    H (Null.atPoint hm) X Y * (T ⬝ᵥ T) = H (Null.atPoint hm) T T * (X ⬝ᵥ Y) := by
  obtain ⟨T,hT,rfl⟩ := unpack T
  obtain ⟨X,hX,rfl⟩ := unpack X
  obtain ⟨Y,hY,rfl⟩ := unpack Y
  rw [H_pack,H_pack,dot_pack,dot_pack]
  apply (eq_iff ((anaDot (anaAdv hX (anaGrad hm)) hY).mul (anaDot hT hT))
    ((anaDot (anaAdv hT (anaGrad hm)) hT).mul (anaDot hX hY))).mpr
  apply dense_relation (P := fun z => ¬ Conic.Nonumbilic m z)
    ((anaDot (anaAdv hX (anaGrad hm)) hY).mul (anaDot hT hT))
    ((anaDot (anaAdv hT (anaGrad hm)) hT).mul (anaDot hX hY)) (by simpa only [not_not] using hu)
  filter_upwards [hm.eventually_analyticAt,(anaGrad hm).continuousAt.eventually_ne hn,
    packed_tangent hm hT ht,packed_tangent hm hX hx,packed_tangent hm hY hy]
    with z hm hn ht hx hy
  intro hu
  obtain ⟨τ,hτ⟩ := real_form hm hn hu
  simp only [Pi.mul_apply,adv,hτ _ _ hx hy,hτ _ _ ht ht]
  ring

theorem local_sphere (hm : AnalyticAt ℝ m p) (hn : gradient m p ≠ 0)
    (hu : ∀ᶠ x in 𝓝 p, ¬ (∀ᶠ y in 𝓝 x, Conic.Nonumbilic m y))
    (ht : T ⬝ᵥ Line.grad (Null.atPoint hm) = 0)
    (hr : evaluate p (T ⬝ᵥ T) ≠ 0) :
    ∃ τ, Spherical (Null.atPoint hm) τ := by
  obtain ⟨g,hg⟩ := inverse_of_value hr
  refine ⟨g * H (Null.atPoint hm) T T,⟨?_⟩⟩
  intro X Y hx hy
  have he := real_relation hm hn hu ht hx hy
  linear_combination g * he - H (Null.atPoint hm) X Y * hg

lemma speed_ne (hm : AnalyticAt ℝ m p) (hn : gradient m p ≠ 0) :
    speed (Null.atPoint hm) ≠ 0 := by
  intro he
  have hs := congrArg (evaluate p) he
  rw [speed,grad_at,dot_pack,evaluate_at,map_zero] at hs
  exact dot_ne hn hs

end Heat.Helmholtz.Umbilic
