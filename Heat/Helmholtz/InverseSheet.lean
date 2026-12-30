module

public import Heat.Helmholtz.InverseRoots

@[expose] public section

/-! A graph with an invertible real Hessian. Its gradient pair is nonzero in every projective null direction. -/

noncomputable section
namespace Heat.Helmholtz.Invertible
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs atPoint diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line hiding read

open ScalarJet (GA read lift solid cvanish)

open Conic Polynomial
open scoped Polynomial


variable {p : Point} {G : Fin 3 → germs p} {w : Direction}

def vec (V : Fin 3 → germs p) : Direction := ev ∘ V

def gradC (g : germs p) := vec (Line.grad g)

def axisC (G : Fin 3 → germs p) := vec (Conic.tangent G)

lemma alongC_zero (w : Direction) (V : Fin 3 → germs p) :
    alongC w 0 V = vec V ⬝ᵥ w := rfl

lemma first (w : Direction) (g : germs p) : J w 1 g = gradC g ⬝ᵥ w := rfl

lemma axisC_eq (G : Fin 3 → germs p) : axisC G = gradC (G 0) ⨯₃ gradC (G 1) := by
  funext i
  fin_cases i <;> simp [axisC,gradC,vec,Conic.tangent,cross_apply,ev]

lemma cross_parallel {v w : Direction} (h : v ⨯₃ w = 0) (hn : v ⬝ᵥ v ≠ 0) :
    ∃ c : ℂ, w = c • v := by
  have he := cross_cross_eq_smul_sub_smul' v v w
  rw [h,map_zero,eq_comm,sub_eq_zero] at he
  refine ⟨(v ⬝ᵥ w)/(v ⬝ᵥ v),?_⟩
  rw [div_eq_inv_mul,←smul_smul,he,inv_smul_smul₀ hn]

lemma base_ne (ht : axisC G ⬝ᵥ axisC G ≠ 0) (hw : Isotropic w) :
    J w 1 (G 0) ≠ 0 ∨ J w 1 (G 1) ≠ 0 := by
  by_contra! hh
  have he : axisC G ⨯₃ w = 0 := by
    rw [axisC_eq,cross_cross_eq_smul_sub_smul,
      ←first,←first,hh.1,hh.2,zero_smul,zero_smul,sub_self]
  obtain ⟨c,hc⟩ := cross_parallel he ht
  have hn : c ≠ 0 := fun h => hw.1 (by rw [hc,h,zero_smul])
  have hz := hw.2
  rw [hc,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul] at hz
  exact mul_ne_zero hn (mul_ne_zero hn ht) hz

lemma vec_add (V W : Fin 3 → germs p) : vec (V+W) = vec V + vec W := by
  funext i
  simp [vec,ev]

lemma vec_scale (g : germs p) (V : Fin 3 → germs p) :
    vec (g • V) = ev g • vec V := by
  funext i
  simp [vec,ev]

structure Sheet (G : Fin 3 → germs p) where
  m : germs p
  l : germs p
  u : germs p
  v : germs p
  r : germs p
  graph : Graph G m l
  left : Line.grad m = u • Line.grad (G 0) + v • Line.grad (G 1)
  right : Line.grad l = v • Line.grad (G 0) + r • Line.grad (G 1)
  regular : axisC G ⬝ᵥ axisC G ≠ 0
  invert : ev u * ev r - ev v ^ 2 ≠ 0

namespace Sheet

variable (s : Sheet G)

lemma m_eq : gradC s.m = ev s.u • gradC (G 0) + ev s.v • gradC (G 1) := by
  rw [gradC,s.left,vec_add,vec_scale,vec_scale]
  rfl

lemma l_eq : gradC s.l = ev s.v • gradC (G 0) + ev s.r • gradC (G 1) := by
  rw [gradC,s.right,vec_add,vec_scale,vec_scale]
  rfl

lemma m_first (w : Direction) :
    J w 1 s.m = ev s.u * J w 1 (G 0) + ev s.v * J w 1 (G 1) := by
  rw [first,s.m_eq,add_dotProduct,smul_dotProduct,smul_dotProduct,first,first]
  rfl

lemma l_first (w : Direction) :
    J w 1 s.l = ev s.v * J w 1 (G 0) + ev s.r * J w 1 (G 1) := by
  rw [first,s.l_eq,add_dotProduct,smul_dotProduct,smul_dotProduct,first,first]
  rfl

lemma visible (hw : Isotropic w) : J w 1 s.m ≠ 0 ∨ J w 1 s.l ≠ 0 := by
  by_contra! hh
  obtain ⟨hm,hl⟩ := hh
  rw [s.m_first] at hm
  rw [s.l_first] at hl
  rcases base_ne s.regular hw with h|h
  · apply mul_ne_zero s.invert h
    linear_combination ev s.r * hm - ev s.v * hl
  apply mul_ne_zero s.invert h
  linear_combination ev s.u * hl - ev s.v * hm

end Sheet

end Heat.Helmholtz.Invertible
