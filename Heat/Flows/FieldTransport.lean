module

public import Heat.Flows.FieldMotion

@[expose] public section

noncomputable section
namespace Heat.Flows
open Filter Set


namespace Spectral
open Polynomial Module


namespace Field
open Bivariate Heat.Helmholtz.Fiber.Order
open scoped Topology
variable {p q v : Labels}

open Reduced.Flat
variable {r s : PolyRow} {a b : GermRow p} {T : PolyMatrix} {V : GermTable p}


variable {S : PolyMatrix} {W : GermTable p}


open scoped ContDiff
open ContinuousLinearMap
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Z : E →L[ℝ] E}



variable [CompleteSpace E]


open Frobenius


def readings (Z : E →L[ℝ] E) (T S : PolyMatrix) (w : Words) :=
  observe Z (extend T S w)

theorem constrained (h : Standard T S p) (Z : E →L[ℝ] E) :
    Constrained (readings Z T S) (List.cons false) (List.cons true)
      (matrixAt Z T) (matrixAt Z S) p := by
  obtain ⟨A,B,hr⟩ := h
  obtain ⟨V,W,ht,hs⟩ := hr.coeff
  refine ⟨⟨ht.analytic Z,hs.analytic Z⟩,fun i => (extend_entries ht hs i).analytic Z,
    fun i w => (extend_entries ht hs i).motion Z e₁ T w,
    fun i w => (extend_entries ht hs i).motion Z e₂ S w,?_⟩
  intro w hw
  funext i
  have he : observe Z (obstruction T S i) p w = 0 := by
    by_cases hi : i = 3
    · subst i
      exact hw []
    exact observe_zero Z (hr.exactRows i hi) w
  rw [obstruction,observe_sub,sub_eq_zero] at he
  rw [Pi.add_apply,Pi.add_apply,Frobenius.left,Frobenius.right,hs.derivative,ht.derivative,
    matrix_apply Z S, matrix_apply Z T,(hs i).motion,(ht i).motion]
  exact he

end Field
end Spectral
end Heat.Flows
