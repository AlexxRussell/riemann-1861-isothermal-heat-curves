module

public import Heat.Helmholtz.RealizeRadius

@[expose] public section

/-! The symmetric series realizes the assigned mixed derivatives at any prescribed center. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace Realize
open Finset

variable {m n k : ℕ} {C B D M : ℝ}

variable {A I : Type*} [CommRing A] {s : I → A} {a b : A}

variable {E : Space A}

variable {o : Point}

def center (E : Space A) (a : A) (o : Point) : Scalar := fun y => (series E a).sum (y-o)

lemma centered (h : 0 < (series E a).radius) (o : Point) :
    HasFPowerSeriesOnBall (center E a o) (series E a) o (series E a).radius := by
  refine ⟨le_rfl,h,fun {y} hy => ?_⟩
  simpa only [center,add_sub_cancel_left,zero_add] using ((series E a).hasFPowerSeriesOnBall h).hasSum hy

lemma series_permute (E : Space A) (a : A) (t : Word n) (σ : Equiv.Perm (Fin n)) :
    series E a n (fun i => axis (t (σ i))) = coefficient E a t := by
  rw [show (fun i => axis (t (σ i))) = axis ∘ (t ∘ σ) from rfl,series_axis,
    coefficient,coefficient,E.word_perm (σ.ofFn_comp_perm t)]

lemma series_derivative (h : 0 < (series E a).radius) (o : Point) (t : Word n) :
    iteratedFDeriv ℝ n (center E a o) o (axis ∘ t) = E.χ (E.word (List.ofFn t) a) := by
  rw [(centered h o).iteratedFDeriv_eq_sum_of_completeSpace (axis ∘ t)]
  simp only [Function.comp_apply,series_permute,sum_const,card_univ,Fintype.card_perm,
    Fintype.card_fin,nsmul_eq_mul,coefficient,mul_div_cancel₀ _ (show (n.factorial:ℝ) ≠ 0 by positivity)]

end Realize

end Heat.Helmholtz.Rational
