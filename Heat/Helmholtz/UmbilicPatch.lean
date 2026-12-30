module

public import Heat.Helmholtz.UmbilicLabels

@[expose] public section

/-! No ordinary moving rank-one chart of a triple can have an open set of umbilic levels. -/

noncomputable section
namespace Heat.Helmholtz.Umbilic
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line (pack grad_at grad_sub cross_pack dot_pack evaluate evaluate_at)
open Conic (RegularGerm inverse_of_value parallel_grad parallel_pair)


variable {a b m : Scalar} {p : Point} {l ρ χ r c : germs p} {α β γ : ℝ}

lemma no_patch (ha : AnalyticAt ℝ a p) (hb : AnalyticAt ℝ b p) (hm : AnalyticAt ℝ m p)
    (hr : regular a b p) (hw : wedge a b p ≠ 0) (hn : gradient m p ≠ 0)
    (h₁ : Line.Eigen α (Null.atPoint ha)) (h₂ : Line.Eigen β (Null.atPoint hb))
    (h₃ : Line.Eigen γ c)
    (hg : Line.grad c = Null.atPoint hm • Line.grad (Null.atPoint ha) + l • Line.grad (Null.atPoint hb))
    (hl : Line.grad l = ρ • Line.grad (Null.atPoint hm))
    (hρ : Line.grad ρ = χ • Line.grad (Null.atPoint hm)) (hχ : Line.ev χ ≠ 0)
    (hs : r ≠ 0) (he : Line.grad (Null.atPoint ha) =
      r • Line.grad (Null.atPoint hm) - ρ • Line.grad (Null.atPoint hb)) :
    ∃ᶠ z in 𝓝 p, ∀ᶠ y in 𝓝 z, Conic.Nonumbilic m y := by
  have hd := Conic.regular_at hm hn
  obtain ⟨h,hh⟩ := parallel_pair hd he hρ
  have hz : χ ≠ 0 := fun he => hχ (by rw [he,Line.ev,map_zero,Complex.ofReal_zero])
  let s : Ruling p := ⟨Null.atPoint ha,Null.atPoint hb,c,Null.atPoint hm,l,ρ,χ,r,h,
    α,β,γ,h₁,h₂,h₃,hg,hl,hρ,he,hh,hz,hs,hd,speed_ne hm hn,
    base_independent ha hb hr,twist_at ha hb hw⟩
  intro hu
  obtain ⟨τ,hτ⟩ := local_sphere hm hn hu s.normal_orthogonal (length_at ha hb hr)
  exact s.impossible hτ

end Heat.Helmholtz.Umbilic
