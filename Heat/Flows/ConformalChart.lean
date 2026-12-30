module

public import Heat.Flows.ConformalRigidity

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Transnormal
open Quadratic Thermal Bivariate Split FiniteHeat Heat.Helmholtz
open scoped ContDiff

variable {B U : Set Point} {a b f : Scalar} {x : Point} {I J : Set ℝ} {u : ℝ → Scalar}
    {E : Point → Point → Prop} {A : Labels → Point} {W : Labels → Labels}
    {p : Labels} {F : Labels → ℝ} {t s : ℝ} {L M : ℝ → ℝ → ℝ}


namespace Translation
variable {l m n z : ℝ → ℝ} {k d μ α β γ δ : ℝ} {v w : Coeff 4}

namespace Conformal
open Heat.Weighted
variable {ζ j j' : ℂ → ℂ} {D : ℂ} {c : Point} {ρ : ℝ}

namespace Branch
variable (h : Branch B d k D ζ) (hx : x ∈ B)
include h hx

lemma ranks : TwoRanks (level ζ) (label D k ζ) B x := by
  have hn : Split.last ≠ 0 := by
    intro e
    exact one_ne_zero (congrFun e 2 : (1:ℝ) = 0)
  refine rank_two_by_rigidity h.dom hx (h.level_analytic hx).contDiffAt (h.label_analytic hx).contDiffAt
    (h.independent hx) hn ?_ (fun _ => h.recover hx)
  intro y hy
  let n := fun z => gradient (label D k ζ) z ⬝ᵥ gradient (label D k ζ) z
  refine ⟨n y - n x,?_⟩
  unfold n
  rw [h.gram_eq hy.1,h.gram_eq hx,pair_eq_iff.mpr hy.2,sub_smul]
  abel

omit hx in
lemma restrict (hs : U ⊆ B) (ho : IsOpen U) : Branch U d k D ζ :=
  ⟨ho,h.scale,h.frequency,h.amplitude,fun _ hy => h.analytic _ (hs hy),fun _ hy => h.slope _ (hs hy)⟩

omit hx in
theorem chart : Chart (third d k h.scale.ne' h.frequency) B (level ζ) (label D k ζ) where
  dom := h.dom
  first := fun _ hy => h.level_analytic hy
  second := fun _ hy => h.label_analytic hy
  reg := fun _ hy => h.independent hy
  image := by
    intro y hy
    refine ⟨_,h.gram_eq hy,?_⟩
    rw [h.drift_eq hy,Pi.zero_apply,smul_zero,add_zero]
    rfl
  varies := fun _ hu ho _ hy => ((h.restrict hu ho).ranks hy).1

end Branch

end Conformal
end Translation
end Transnormal
end Heat.Flows
