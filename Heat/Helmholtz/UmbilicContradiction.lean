module

public import Heat.Helmholtz.UmbilicTwist

@[expose] public section

/-! Elimination of the normal Laplacian excludes a patch of umbilic levels. -/

noncomputable section
namespace Heat.Helmholtz.Umbilic
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line (pack grad_at grad_sub cross_pack dot_pack evaluate evaluate_at)
open Conic (RegularGerm inverse_of_value parallel_grad parallel_pair)


namespace Ruling

variable {p : Point} (s : Ruling p)


lemma eliminate {τ : germs p} (hu : Spherical s.m τ) :
    2*s.C*(s.a*s.A + s.ρ*s.b*s.B - s.h*s.C - 2*s.r*τ) - s.P*s.C =
      (s.K - 3*s.χ*s.C) * s.d := by
  have he : 2*s.C*Line.lap s.m = 4*τ*s.C + walk s.N s.C := hu.trace s.positive
  linear_combination 2*s.C * s.drift + s.r * he + s.normal_trace

theorem impossible {τ : germs p} (hu : Spherical s.m τ) : False := by
  have ht := s.scalar_on_fibre hu s.walkC
  have he := congrArg (walk s.V) (s.eliminate hu)
  have h₂ : walk s.V 2 = 0 := by
    rw [← one_add_one_eq_two,walk_add,show walk s.V 1 = 0 from walk_const _ 1,zero_add]
  have h₃ : walk s.V 3 = 0 := by
    rw [show (3 : germs p) = const p 3 from (map_ofNat _ _).symm,walk_const]
  have ha : walk s.V s.a = 0 := walk_const _ _
  have hb : walk s.V s.b = 0 := walk_const _ _
  simp only [walk_mul,walk_add,walk_sub,ha,hb,h₂,h₃,ht,s.walkC,s.walkρ,s.walkA,s.walkB,
    s.walkh,s.walkr,s.walkP,s.walkK,s.walkχ,zero_mul,mul_zero,zero_add,add_zero,sub_zero] at he
  exact (mul_ne_zero s.coefficient s.walkd) he.symm

end Ruling

end Heat.Helmholtz.Umbilic
