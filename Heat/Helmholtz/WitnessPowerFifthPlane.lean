module

public import Heat.Helmholtz.WitnessPowerFifthModes

@[expose] public section

/-! Compute the quintic curvature test using ordinary directional differentiation on the plane. -/

noncomputable section
namespace Heat.Helmholtz.Witness
open Flows Real Matrix Set Filter
open scoped Topology ContDiff

namespace Power

namespace Fifth

variable (a : Coeff)

def u (p : Point) :=
  4*(15*p 0^2 - 2*H a p*p 0 + G a p) + (30*p 0 - 2*H a p)
def v (p : Point) := -(2*Hz a p*p 0) + Gz a p

def data : Data :=
  ⟨u a,v a,fun p => 4*(30*p 0 - 2*H a p)+30,fun p => -(210*p 0)+14*H a p - 30,
    fun p => -(2*Hz a p),fun p => 330*v a p + 22*Hz a p*u a p,fun p => 210*u a p⟩

lemma along_u : Along (data a).W (data a).u ((data a).M 4) := by
  apply along_line (by intro p;apply ContDiffAt.analyticAt;unfold data u H G;dsimp;fun_prop)
  intro p
  have hd (m n : ℝ) : HasDerivAt (fun t : ℝ => u a (p + t • ![m,0,n]))
      (m*(4*(30*p 0 - 2*H a p)+30) + n*(4*v a p + -(2*Hz a p))) 0 := by
    simp only [u,v,H,G,Hz,Gz,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Matrix.cons_val]
    compute_derivative
  simpa only [Data.M,Data.W,data,Nat.cast_ofNat,neg_mul,← sub_eq_add_neg] using
    hd (v a p) (-u a p)

lemma along_v : Along (data a).W (data a).v (data a).N := by
  apply along_line (by intro p;apply ContDiffAt.analyticAt;unfold data v Hz Gz;dsimp;fun_prop)
  intro p
  have hd (m n : ℝ) : HasDerivAt (fun t : ℝ => v a (p + t • ![m,0,n]))
      (m*(-(2*Hz a p)) + n*(-(210*p 0)+14*H a p - 30)) 0 := by
    simp only [v,H,Hz,Gz,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Matrix.cons_val]
    compute_derivative
  simpa only [Data.N,Data.W,data,neg_mul,← sub_eq_add_neg] using hd (v a p) (-u a p)

lemma along_s : Along (data a).W (data a).s (data a).X := by
  apply along_line (by intro p;apply ContDiffAt.analyticAt;unfold Data.s data H;dsimp;fun_prop)
  intro p
  simp only [Data.W,Data.s,data,H,Hz,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Matrix.cons_val]
  compute_derivative

lemma along_l : Along (data a).W (data a).l (data a).Y := by
  apply along_line (by intro p;apply ContDiffAt.analyticAt;dsimp [data,Hz];fun_prop)
  intro p
  simp only [Data.W,data,Hz,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Matrix.cons_val]
  compute_derivative

lemma tracks : Tracks (data a) 4 (F a) (P a) (Q a) (T a) := by
  refine ⟨?_,along_u a,along_v a,along_s a,along_l a⟩
  intro p hp
  change p 1 = 0 at hp
  norm_num [F,P,Q,T,r,data,u,v,hp]
  constructor <;> ring

end Fifth

end Power

end Heat.Helmholtz.Witness
