module

public import Heat.Flows.TranslationDiskRatio

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace TranslationODE
open Heat.Helmholtz Transnormal.Translation Transnormal.Translation.Conformal
open Quadratic Bivariate Heat.Weighted
open scoped ContDiff
namespace Disk

variable {p x : Point} {q : Labels} {ρ : ℝ} {z : ℂ} {f g : Scalar} {j h : ℂ → ℂ}

open Spatial
variable {a b : Scalar} {k d : ℝ}

/-- The exponential of the second holomorphic function is affine.
Its unique zero is the missing axis of the fourth family. -/
lemma FourthLifts.affine (H : FourthLifts p ρ k j h) (hk : k ≠ 0) :
    ∃ (m v : ℂ) (l c : ℝ), m ≠ 0 ∧ l ≠ 0 ∧ ∀ z ∈ disk p ρ,
      Complex.exp (h z) = m*z + v ∧ (h z).im = l*(j z).re+c := by
  obtain ⟨C,hC,h₀,he⟩ := H.ratio
  obtain ⟨c,hc⟩ := H.arguments hC he
  obtain ⟨A,hA,ha⟩ := H.factor hk
  have ht (z) (hz : z ∈ disk p ρ) :
      HasDerivAt (fun w => Complex.exp (h w) - C*A*w) 0 z := by
    refine ((H.right _ hz).differentiableAt.hasDerivAt.cexp.sub
      ((hasDerivAt_id' z).const_mul (C*A))).congr_deriv ?_
    rw [he _ hz,ha _ hz,Complex.exp_neg]
    field_simp
    ring
  obtain ⟨v,hv⟩ := uniform ht
  have hn : C ≠ 0 := fun hn => h₀ (by rw [hn,Complex.zero_im])
  refine ⟨C*A,v,C.im,c,mul_ne_zero hn hA,h₀,fun z hz => ⟨?_,hc z hz⟩⟩
  rw [← hv z hz,add_sub_cancel]

end Disk
end TranslationODE
end Heat.Flows
