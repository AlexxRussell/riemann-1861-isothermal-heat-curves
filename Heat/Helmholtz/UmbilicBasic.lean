module

public import Heat.Helmholtz.UmbilicRuling

@[expose] public section

/-! The normal speed is basic, and the mixed Gram entry enters the drift equation linearly. -/

noncomputable section
namespace Heat.Helmholtz.Umbilic
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line (pack grad_at grad_sub cross_pack dot_pack evaluate evaluate_at)
open Conic (RegularGerm inverse_of_value parallel_grad parallel_pair)


namespace Ruling

variable {p : Point} (s : Ruling p)


lemma lapA : Line.lap s.A = s.a * s.A := s.eA
lemma lapB : Line.lap s.B = s.b * s.B := s.eB
lemma lapc : Line.lap s.c = s.g * s.c := s.ec

lemma energy :
    s.r*s.C = s.g*s.c - s.a*s.m*s.A - s.b*s.l*s.B := by
  have he := congrArg divergence s.graph
  rw [divergence_grad,divergence_add,divergence_smul,divergence_smul,divergence_grad,
    divergence_grad,s.lapA,s.lapB,s.lapc,s.label,s.slope,dotProduct_sub,dotProduct_smul,
    dotProduct_smul,smul_dotProduct] at he
  simp only [smul_eq_mul] at he
  unfold C speed
  linear_combination -he

lemma drift :
    s.a*s.A + s.ρ*s.b*s.B = s.r * Line.lap s.m + s.h*s.C - 2*s.χ*s.d := by
  have he := congrArg divergence s.label
  rw [divergence_grad,divergence_sub,divergence_smul,divergence_smul,divergence_grad,
    divergence_grad,s.lapA,s.lapB,s.ratio,s.bend,sub_dotProduct,smul_dotProduct,
    smul_dotProduct,smul_dotProduct,dotProduct_comm (Line.grad s.B)] at he
  simp only [smul_eq_mul] at he
  unfold C d speed N
  linear_combination he

lemma walkA : walk s.V s.A = 0 :=
  (dotProduct_comm _ _).trans (dot_self_cross _ _)
lemma walkB : walk s.V s.B = 0 :=
  (dotProduct_comm _ _).trans (dot_cross_self _ _)
lemma walkm : walk s.V s.m = 0 := s.normal_orthogonal

lemma walkc : walk s.V s.c = 0 := by
  rw [walk,s.graph,dotProduct_add,dotProduct_smul,dotProduct_smul]
  change s.m • walk s.V s.A + s.l • walk s.V s.B = 0
  rw [s.walkA,s.walkB,smul_zero,smul_zero,add_zero]

lemma constant_pair {f r t : germs p}
    (h : Line.grad f = r • s.N - t • Line.grad s.B) : walk s.V f = 0 := by
  rw [walk,h,dotProduct_sub,dotProduct_smul,dotProduct_smul,s.normal_orthogonal]
  change r • (0 : germs p) - t • walk s.V s.B = 0
  rw [s.walkB,smul_zero,smul_zero,sub_zero]

lemma constant_normal {f r : germs p} (h : Line.grad f = r • s.N) : walk s.V f = 0 := by
  rw [walk,h,dotProduct_smul,s.normal_orthogonal,smul_zero]

lemma walkl : walk s.V s.l = 0 := s.constant_normal s.slope
lemma walkρ : walk s.V s.ρ = 0 := s.constant_normal s.bend
lemma walkr : walk s.V s.r = 0 := s.constant_pair s.ratio

lemma walkχ : walk s.V s.χ = 0 := by
  obtain ⟨ϕ,hϕ⟩ := parallel_grad s.ordinary s.bend
  exact s.constant_normal hϕ

lemma walkh : walk s.V s.h = 0 := by
  obtain ⟨ϕ,hϕ⟩ := parallel_grad s.ordinary s.bend
  obtain ⟨ψ,hψ⟩ := parallel_pair s.ordinary s.ratio hϕ
  exact s.constant_pair hψ

lemma walkC : walk s.V s.C = 0 := by
  have he := congrArg (walk s.V) s.energy
  simp only [walk_mul,walk_sub,s.walkr,a,b,g,walk_const,s.walkc,s.walkA,s.walkB,s.walkm,
    s.walkl,mul_zero,zero_mul,add_zero,zero_add,sub_zero] at he
  exact (mul_eq_zero.mp he).resolve_left s.smooth

end Ruling

end Heat.Helmholtz.Umbilic
