module

public import Heat.Helmholtz.TransnormalDistance
public import Heat.Helmholtz.RankThreeAtlas

@[expose] public section

/-! The speed of a distance profile has zero vertical derivative and therefore bounds the Gram rank by three. -/

noncomputable section
namespace Heat.Helmholtz
open Flows Matrix Set Filter
open scoped Topology ContDiff

variable {B : Set Point} {a b c : Scalar} {μ ν σ d z : ℝ}
  {p : Point} {A : Support} {F : ℝ → ℝ}

lemma first_speed_zero (ho : IsOpen B) (ha : EigenOn B a μ) (hb : EigenOn B b ν)
    (hr : ∀ x ∈ B, regular a b x) (hd : ¬ Active B a (speedSq a)) (hx : p ∈ B) :
    first a b p 0 = 0 := by
  have ha' := Reg.eigen_analytic ho ha p hx
  have hb' := Reg.eigen_analytic ho hb p hx
  have hn : gradient a p ≠ 0 := fun he => hr _ hx (by rw [he,map_zero,LinearMap.zero_apply])
  have hs : gradient a p ⨯₃ gradient (speedSq a) p = 0 :=
    not_not.mp (fun h => hd ⟨p,hx,h⟩)
  obtain ⟨r,he⟩ := parallel hs hn
  rw [first,←Z_coord _ _ (anaGram ha' hb')]
  change D (tangent a b p) (speedSq a) p = 0
  rw [D_grad _ (show AnalyticAt ℝ (speedSq a) p from anaDot (anaGrad ha') (anaGrad ha')),
    he,smul_dotProduct,tangent,dot_self_cross,smul_zero]

lemma transnormal_volume (ho : IsOpen B) (ha : EigenOn B a μ) (hb : EigenOn B b ν)
    (hr : ∀ x ∈ B, regular a b x) (hd : ¬ Active B a (speedSq a)) (hx : p ∈ B) :
    volume a b p = 0 := by
  have ha' := Reg.eigen_analytic ho ha
  have hb' := Reg.eigen_analytic ho hb
  have step {A : Point → Point} (hA : AnalyticOnNhd ℝ A B) (h : ∀ x ∈ B, A x 0 = 0) :
      ∀ x ∈ B, Z a b A x 0 = 0 := by
    intro x hy
    rw [←Z_coord a b (hA _ hy)]
    have he : (fun y => A y 0) =ᶠ[𝓝 x] fun _ => 0 := (ho.eventually_mem hy).mono h
    exact (D_congr (tangent a b x) he).trans (D_const _ _ _)
  have h₁ (x) (h : x ∈ B) := first_speed_zero ho ha hb hr hd h
  have h₂ : ∀ x ∈ B, second a b x 0 = 0 :=
    step (fun y h => anaFirst (ha' _ h) (hb' _ h)) h₁
  have h₃ : ∀ x ∈ B, third a b x 0 = 0 :=
    step (fun y h => anaSecond (ha' _ h) (hb' _ h)) h₂
  simp [volume,wedge,dotProduct,Fin.sum_univ_three,cross_apply,h₁ p hx,h₂ p hx,h₃ p hx]

end Heat.Helmholtz
