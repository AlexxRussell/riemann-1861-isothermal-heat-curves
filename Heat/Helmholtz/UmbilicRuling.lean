module

public import Heat.Helmholtz.UmbilicLocal

@[expose] public section

/-! Differential data of a moving rank-one graph in either ordering of the two labels. -/

noncomputable section
namespace Heat.Helmholtz.Umbilic
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line (pack grad_at grad_sub cross_pack dot_pack evaluate evaluate_at)
open Conic (RegularGerm inverse_of_value parallel_grad parallel_pair)


variable {p : Point}

def divergence (X : Vec p) := ∑ i, diff (axis i) (X i)

lemma divergence_grad (f : germs p) : divergence (Line.grad f) = Line.lap f := by
  rw [divergence,Fin.sum_univ_three]
  rfl

lemma divergence_add (X Y : Vec p) : divergence (X + Y) = divergence X + divergence Y := by
  simp only [divergence,Pi.add_apply,diff_add,Finset.sum_add_distrib]

lemma divergence_sub (X Y : Vec p) : divergence (X - Y) = divergence X - divergence Y := by
  simp only [divergence,Pi.sub_apply,diff_sub,Finset.sum_sub_distrib]

lemma divergence_smul (f : germs p) (X : Vec p) :
    divergence (f • X) = Line.grad f ⬝ᵥ X + f * divergence X := by
  simp only [divergence,Pi.smul_apply,smul_eq_mul,diff_mul,Finset.sum_add_distrib,Finset.mul_sum]
  rfl

def fibreAxis (A B : germs p) := Line.grad A ⨯₃ Line.grad B

def metric (A B : germs p) : Vec p :=
  ![speed A,Line.grad A ⬝ᵥ Line.grad B,speed B]

def Twisted (A B : germs p) : Prop :=
  let V := fibreAxis A B
  let X := transport V (metric A B)
  X ⨯₃ transport V X ≠ 0

structure Ruling (p : Point) where
  A : germs p
  B : germs p
  c : germs p
  m : germs p
  l : germs p
  ρ : germs p
  χ : germs p
  r : germs p
  h : germs p
  α : ℝ
  β : ℝ
  γ : ℝ
  eA : Line.Eigen α A
  eB : Line.Eigen β B
  ec : Line.Eigen γ c
  graph : Line.grad c = m • Line.grad A + l • Line.grad B
  slope : Line.grad l = ρ • Line.grad m
  bend : Line.grad ρ = χ • Line.grad m
  label : Line.grad A = r • Line.grad m - ρ • Line.grad B
  ratio : Line.grad r = h • Line.grad m - χ • Line.grad B
  changing : χ ≠ 0
  smooth : r ≠ 0
  ordinary : RegularGerm m
  positive : speed m ≠ 0
  transverse : fibreAxis A B ⬝ᵥ fibreAxis A B ≠ 0
  twisted : Twisted A B

namespace Ruling

variable (s : Ruling p)

abbrev N := Line.grad s.m
abbrev V := fibreAxis s.A s.B
abbrev C := speed s.m
abbrev d := s.N ⬝ᵥ Line.grad s.B
abbrev a := const p s.α
abbrev b := const p s.β
abbrev g := const p s.γ

lemma normal_orthogonal : s.V ⬝ᵥ s.N = 0 := by
  apply mul_left_cancel₀ s.smooth
  have he : s.V ⬝ᵥ Line.grad s.A = 0 := by
    rw [dotProduct_comm]
    exact dot_self_cross _ _
  have hf : s.V ⬝ᵥ Line.grad s.B = 0 := by
    rw [dotProduct_comm]
    exact dot_cross_self _ _
  rw [s.label,dotProduct_sub,dotProduct_smul,dotProduct_smul,hf,smul_zero,sub_zero,
    smul_eq_mul] at he
  rw [mul_zero]
  exact he

lemma normal_independent : s.N ⨯₃ Line.grad s.B ≠ 0 := by
  intro hz
  have he : s.V = 0 := by
    rw [V,fibreAxis,s.label,map_sub,LinearMap.sub_apply,map_smul,map_smul,LinearMap.smul_apply,
      LinearMap.smul_apply,cross_self,smul_zero,sub_zero]
    exact congrArg (s.r • ·) hz |>.trans (smul_zero _)
  exact s.transverse (by change s.V ⬝ᵥ s.V = 0; rw [he,zero_dotProduct])

lemma scalar_on_fibre {τ : germs p} (hu : Spherical s.m τ) (hc : walk s.V s.C = 0) :
    walk s.V τ = 0 := by
  have hr : (s.N ⨯₃ s.V) ⬝ᵥ (s.N ⨯₃ s.V) ≠ 0 := by
    rw [cross_dot_cross,s.normal_orthogonal,mul_zero,sub_zero]
    exact mul_ne_zero s.positive s.transverse
  exact hu.constant s.positive s.normal_orthogonal hc
    ((dotProduct_comm _ _).trans (dot_self_cross _ _)) (dot_cross_self _ _) hr

end Ruling

end Heat.Helmholtz.Umbilic
