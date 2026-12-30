module

public import Heat.Flows.ConnectionTest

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


namespace Connection

open Reduced
variable {M N : Law}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Z : E →L[ℝ] E} {r s : PolyRow} {F : Family} {a : ℝ}


lemma test_transverse (M N : Law) (Z : E →L[ℝ] E) (w : Data E) (p : Labels) :
    M.a p • test Z p w (build M N).xx + M.b p • test Z p w (build M N).xy +
      M.c p • w 1 + M.d p • w 2 + test Z p w (build M N).yy = 0 := by
  rw [Pair.yy,map_neg,map_add,map_add,map_add]
  simp only [build,test_const,test_unit,add_neg_cancel]

lemma test_residual (M N : Law) (Z : E →L[ℝ] E) (w : Data E) (p : Labels) :
    test Z p w (build M N).residual = Z (w 0) - N.c p • w 1 - N.d p • w 2 := by
  simp only [Pair.residual,build,map_sub,test_const,test_unit]
  rw [test_scale,test_unit,aeval_X]

lemma Regular.test_spectral (h : Regular M N p) (Z : E →L[ℝ] E) (w : Data E) :
    N.a p • test Z p w (build M N).xx + N.b p • test Z p w (build M N).xy +
      N.c p • w 1 + N.d p • w 2 = Z (w 0) := by
  rw [Pair.xx,Pair.xy,map_add,map_sub,test_scale _ _ (build M N).r,
    test_scale _ _ (build M N).s,r_value,s_value,apply_C,apply_C,test_residual]
  rw [show (build M N).lb = lift N.b from rfl,show (build M N).la = lift N.a from rfl,
    test_const,test_const,test_unit]
  let R := Z (w 0) - N.c p • w 1 - N.d p • w 2
  let U := frozen M N p
  change U.la • (U.r • R + U.lb • w 3) + U.lb • (U.s • R - U.la • w 3) + _ + _ = _
  calc
    _ = (U.la*U.r + U.lb*U.s) • R + N.c p • w 1 + N.d p • w 2 := by module
    _ = _ := by rw [U.bezout h.frozen_good,one_smul];unfold R;abel


end Connection
end Field
end Spectral
end Heat.Flows
