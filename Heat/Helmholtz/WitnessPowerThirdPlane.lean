module

public import Heat.Helmholtz.WitnessPowerThirdModes

@[expose] public section

/-! The cubic curvature test on y = 0. -/

noncomputable section
namespace Heat.Helmholtz.Witness
open Flows Real Matrix Set Filter
open scoped Topology ContDiff

namespace Power

namespace Third

variable (a : Coeff)

def u (p : Point) := 2*(P a p*p 0 + a.α*p 2^3 + (3*a.β+6)*p 2^2 + a.γ*p 2 + a.δ) + P a p
def v (p : Point) := - (2*a.α*p 0) + 3*a.α*p 2^2 + 2*(3*a.β+6)*p 2 + a.γ

def data : Data :=
  ⟨u a,v a,fun p => 2*P a p,fun p => 6*a.α*p 2 + 2*(3*a.β+6),
    fun _ => -(2*a.α),fun p => 10*a.α*u a p,fun _ => 0⟩

lemma along_u : Along (data a).W (data a).u ((data a).M 2) := by
  apply along_line (by intro p;apply ContDiffAt.analyticAt;unfold data u P;dsimp;fun_prop)
  intro p
  simp only [Data.W,Data.M,data,u,v,P,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Matrix.cons_val]
  compute_derivative

lemma along_v : Along (data a).W (data a).v (data a).N := by
  apply along_line (by intro p;apply ContDiffAt.analyticAt;unfold data v;dsimp;fun_prop)
  intro p
  simp only [Data.W,Data.N,data,v,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Matrix.cons_val]
  compute_derivative

lemma along_s : Along (data a).W (data a).s (data a).X := by
  apply along_line (by intro p;apply ContDiffAt.analyticAt;unfold Data.s data P;dsimp;fun_prop)
  intro p
  simp only [Data.W,Data.s,data,P,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Matrix.cons_val]
  compute_derivative

lemma tracks : Tracks (data a) 2 (F a) (P a) (Q a) (T a) := by
  refine ⟨?_,along_u a,along_v a,along_s a,Along.const _ _⟩
  intro p hp
  change p 1 = 0 at hp
  simp only [F,Q,T,data,u,v,hp]
  norm_num

end Third

end Power

end Heat.Helmholtz.Witness
