module

public import Heat.Helmholtz.UmbilicBasic

@[expose] public section

/-! Differentiate the normal-speed identity before eliminating the mixed Gram entry. -/

noncomputable section
namespace Heat.Helmholtz.Umbilic
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line (pack grad_at grad_sub cross_pack dot_pack evaluate evaluate_at)
open Conic (RegularGerm inverse_of_value parallel_grad parallel_pair)


namespace Ruling

variable {p : Point} (s : Ruling p)


abbrev P := (s.g-s.a)*s.m*s.r - s.a*s.A - s.b*s.ρ*s.B - s.h*s.C
abbrev K := (s.g-s.b)*s.l - s.ρ*(s.g-s.a)*s.m

lemma walkP : walk s.V s.P = 0 := by
  simp only [P,walk_mul,walk_sub,s.walkr,a,b,g,walk_const,s.walkA,s.walkB,s.walkm,s.walkρ,
    s.walkh,s.walkC,mul_zero,zero_mul,add_zero,sub_zero]

lemma walkK : walk s.V s.K = 0 := by
  simp only [K,walk_mul,walk_sub,a,b,g,walk_const,s.walkm,s.walkρ,s.walkl,
    mul_zero,zero_mul,add_zero,sub_zero]

lemma derivative (X : Vec p) :
    s.r * walk X s.C = s.P * walk X s.m + (s.K + s.χ*s.C) * walk X s.B := by
  have he := congrArg (walk X) s.energy
  simp only [walk_mul,walk_sub,a,b,g,walk_const] at he
  simp only [walk,s.graph,s.label,s.slope,s.ratio,dotProduct_add,dotProduct_sub,
    dotProduct_smul,smul_eq_mul] at he
  unfold P K a b g walk
  linear_combination he

lemma normal_trace :
    s.r * walk s.N s.C = s.P*s.C + (s.K + s.χ*s.C) * s.d :=
  s.derivative s.N

lemma transversal : walk (s.N ⨯₃ s.V) s.B ≠ 0 := by
  have hh : s.V = s.r • (s.N ⨯₃ Line.grad s.B) := by
    rw [V,fibreAxis,s.label,map_sub,LinearMap.sub_apply,map_smul,map_smul,LinearMap.smul_apply,
      LinearMap.smul_apply,cross_self,smul_zero,sub_zero]
  intro hz
  rw [walk,dotProduct_comm,triple_product_permutation,triple_product_permutation,← cross_anticomm,dotProduct_neg,
    neg_eq_zero] at hz
  have he : s.V ⬝ᵥ s.V = s.V ⬝ᵥ (s.r • (s.N ⨯₃ Line.grad s.B)) :=
    congrArg (fun z => s.V ⬝ᵥ z) hh
  apply s.transverse
  rw [dotProduct_smul,hz,smul_zero] at he
  exact he

lemma coefficient : s.K - 3*s.χ*s.C ≠ 0 := by
  let X := s.N ⨯₃ s.V
  have hx : walk X s.m = 0 :=
    (dotProduct_comm _ _).trans (dot_self_cross _ _)
  have hy : walk X s.l = 0 := by
    rw [walk,s.slope,dotProduct_smul,show X ⬝ᵥ Line.grad s.m = 0 from hx,smul_zero]
  have hz : walk X s.ρ = 0 := by
    rw [walk,s.bend,dotProduct_smul,show X ⬝ᵥ Line.grad s.m = 0 from hx,smul_zero]
  have ht : walk X s.χ = 0 := by
    obtain ⟨ϕ,hϕ⟩ := parallel_grad s.ordinary s.bend
    rw [walk,hϕ,dotProduct_smul,show X ⬝ᵥ Line.grad s.m = 0 from hx,smul_zero]
  have hk : walk X s.K = 0 := by
    simp only [K,walk_mul,walk_sub,a,b,g,walk_const,hx,hy,hz,
      mul_zero,zero_mul,add_zero,sub_zero]
  intro h
  have he := sub_eq_zero.mp h
  have h₃ : (3 : germs p) = const p 3 := (map_ofNat _ _).symm
  have hn := congrArg (walk X) he
  rw [hk,walk_mul,walk_mul,h₃,walk_const,ht,zero_mul,mul_zero,add_zero,zero_mul,zero_add] at hn
  have hz₃ : const p 3 ≠ 0 := (map_ne_zero (const p)).mpr (by norm_num)
  have hc := (mul_eq_zero.mp hn.symm).resolve_left (mul_ne_zero hz₃ s.changing)
  have hs := s.derivative X
  rw [hx,hc,mul_zero,mul_zero,zero_add,he] at hs
  have h₄ : (4 : germs p) ≠ 0 := by
    intro h₄
    have hh := congrArg (evaluate p) h₄
    rw [map_ofNat,map_zero] at hh
    norm_num at hh
  apply mul_ne_zero (mul_ne_zero (mul_ne_zero h₄ s.changing) s.positive) s.transversal
  change 4 * s.χ * s.C * walk X s.B = 0
  linear_combination -hs

end Ruling

end Heat.Helmholtz.Umbilic
