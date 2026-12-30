module

public import Heat.Helmholtz.UmbilicTrace

@[expose] public section

/-! Real null tangents detect precisely the failure of a scalar second fundamental form. -/

noncomputable section
namespace Heat.Helmholtz.Umbilic
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line (pack grad_at grad_sub cross_pack dot_pack evaluate evaluate_at)
open Conic (RegularGerm inverse_of_value parallel_grad parallel_pair)


variable {p : Point} {m : Scalar} {X Y : Point → Point}

lemma real_form (hm : AnalyticAt ℝ m p) (hn : gradient m p ≠ 0)
    (hu : ¬ Conic.Nonumbilic m p) :
    ∃ τ : ℝ, ∀ X Y : Point, X ⬝ᵥ gradient m p = 0 → Y ⬝ᵥ gradient m p = 0 →
      D X (gradient m) p ⬝ᵥ Y = τ * (X ⬝ᵥ Y) := by
  unfold Conic.Nonumbilic at hu
  push Not at hu
  obtain ⟨u,v,hv,hl,hs⟩ := hu
  rw [Symbol.line,D_grad _ hm,D_grad _ hm] at hl
  rw [Symbol.square,Symbol.gradient_second hm,Symbol.gradient_second hm,Symbol.gradient_second hm] at hs
  have h₁ : D u (gradient m) p ⬝ᵥ u = D v (gradient m) p ⬝ᵥ v := by
    apply sub_eq_zero.mp
    simpa using congrArg Complex.re hs
  have h₂ : D v (gradient m) p ⬝ᵥ u = 0 := by
    have he := congrArg Complex.im hs
    simp at he
    exact he
  have h₃ : D u (gradient m) p ⬝ᵥ v + D v (gradient m) p ⬝ᵥ u = 0 := by
    rw [D_grad_symm u v hm,h₂,add_zero]
  obtain ⟨k,hk⟩ := Conic.conformal hv hn hl (fderiv ℝ (gradient m) p) h₁ h₃
  refine ⟨k/2,?_⟩
  intro x y hx hy
  have he : D x (gradient m) p ⬝ᵥ y + D y (gradient m) p ⬝ᵥ x = k * (x ⬝ᵥ y) :=
    hk x y hx hy
  rw [D_grad_symm y x hm] at he
  linear_combination he/2

lemma unpack (X : Vec p) : ∃ Y : Point → Point, ∃ hY : AnalyticAt ℝ Y p, pack hY = X := by
  choose F hF he using fun i => rep (X i)
  have hf : AnalyticAt ℝ (fun x i => F i x) p :=
    (contDiffAt_pi.mpr (fun i => (hF i).contDiffAt (n := ω))).analyticAt
  exact ⟨_,hf,funext he⟩

lemma walk_pack (hx : AnalyticAt ℝ X p) (hm : AnalyticAt ℝ m p) :
    walk (pack hx) (Null.atPoint hm) = Null.atPoint (anaAdv hx hm) := by
  rw [walk,grad_at,dot_pack,eq_iff]
  filter_upwards [hm.eventually_analyticAt] with x hm
  rw [adv,D_grad _ hm,dotProduct_comm]

lemma transport_pack (hx : AnalyticAt ℝ X p) (hy : AnalyticAt ℝ Y p) :
    transport (pack hx) (pack hy) = pack (anaAdv hx hy) := by
  funext i
  rw [transport,pack,walk_pack,pack,eq_iff]
  exact hy.eventually_analyticAt.mono fun _ h => D_coord _ h i

lemma H_pack (hm : AnalyticAt ℝ m p) (hx : AnalyticAt ℝ X p) (hy : AnalyticAt ℝ Y p) :
    H (Null.atPoint hm) (pack hx) (pack hy) =
      Null.atPoint (anaDot (anaAdv hx (anaGrad hm)) hy) := by
  rw [H,grad_at,transport_pack,dot_pack]

end Heat.Helmholtz.Umbilic
