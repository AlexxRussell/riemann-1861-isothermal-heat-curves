module

public import Heat.Flows.ConnectionMain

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


def frozen (M N : Law) (p : Labels) : Pair ℝ :=
  ⟨M.a p,M.b p,0,0,N.a p,N.b p,0,0,(disc M N p)⁻¹,1⟩

lemma Regular.frozen_good (h : Regular M N p) : (frozen M N p).Good := inv_mul_cancel₀ h.ne

lemma r_value (M N : Law) (p : Labels) :
    (build M N).r p = Polynomial.C (frozen M N p).r := by
  simp only [Pair.r,build,lift,Pi.mul_apply,Pi.sub_apply,Pi.inv_apply,frozen,map_sub,map_mul]

lemma s_value (M N : Law) (p : Labels) :
    (build M N).s p = Polynomial.C (frozen M N p).s := by
  simp only [Pair.s,build,lift,Pi.mul_apply,Pi.inv_apply,frozen,map_mul]

lemma main_residual (M N : Law) (p : Labels) :
    Main (build M N).residual p 2 (frozen M N p).residual := by
  have h₁ := ((main_unit 1 p).scale (F := lift N.c) (a := N.c p) rfl).raise (m := 2) (by decide)
  have h₂ := ((main_unit 2 p).scale (F := lift N.d) (a := N.d p) rfl).raise (m := 2) (by decide)
  have he : (frozen M N p).residual = axis 0 - 0 - 0 := by
    simp only [Pair.residual,frozen,one_smul,zero_smul]
    rfl
  rw [he]
  exact ((main_var p).sub h₁).sub h₂

lemma main_xx (M N : Law) (p : Labels) : Main (build M N).xx p 2 (frozen M N p).xx :=
  ((main_residual M N p).scale (r_value M N p)).add
    ((main_unit 3 p).scale (F := lift N.b) (a := N.b p) rfl)

lemma main_xy (M N : Law) (p : Labels) : Main (build M N).xy p 2 (frozen M N p).xy :=
  ((main_residual M N p).scale (s_value M N p)).sub
    ((main_unit 3 p).scale (F := lift N.a) (a := N.a p) rfl)

lemma main_yy (M N : Law) (p : Labels) : Main (build M N).yy p 2 (frozen M N p).yy := by
  have h₁ := ((main_unit 1 p).scale (F := lift M.c) (a := M.c p) rfl).raise (m := 2) (by decide)
  have h₂ := ((main_unit 2 p).scale (F := lift M.d) (a := M.d p) rfl).raise (m := 2) (by decide)
  have hx := (main_xx M N p).scale (F := lift M.a) (a := M.a p) rfl
  have hy := (main_xy M N p).scale (F := lift M.b) (a := M.b p) rfl
  have he : (frozen M N p).yy =
      -(M.a p • (frozen M N p).xx + M.b p • (frozen M N p).xy + 0 + 0) := by
    simp only [Pair.yy,frozen,zero_smul]
  rw [he]
  exact (((hx.add hy).add h₁).add h₂).neg


end Connection
end Field
end Spectral
end Heat.Flows
