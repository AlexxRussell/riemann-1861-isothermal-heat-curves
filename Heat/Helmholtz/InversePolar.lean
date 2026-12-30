module

public import Heat.Helmholtz.InverseIncidence

@[expose] public section

/-! The pullback of the Hessian to the horizontal plane. At a projective null direction the associated covector is nonzero and annihilates the fibre. -/

noncomputable section
namespace Heat.Helmholtz.Invertible
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs atPoint diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line hiding read

open ScalarJet (GA read lift solid cvanish)

open Conic Polynomial
open scoped Polynomial

variable {p : Point} {G : Fin 3 → germs p} {s : Sheet G}
  {a z b : ℂ} {q u v w : Direction}


def response (s : Sheet G) (w : Direction) :=
  J w 1 s.m • gradC (G 0) + J w 1 s.l • gradC (G 1)

lemma response_dot (s : Sheet G) (w q : Direction) :
    response s w ⬝ᵥ q = J w 1 s.m * J q 1 (G 0) + J w 1 s.l * J q 1 (G 1) := by
  rw [response,add_dotProduct,smul_dotProduct,smul_dotProduct]
  rfl

lemma response_symm (s : Sheet G) (w q : Direction) :
    response s w ⬝ᵥ q = response s q ⬝ᵥ w := by
  simp only [response_dot,s.m_first,s.l_first]
  ring

lemma response_axis (s : Sheet G) (w : Direction) :
    response s w ⬝ᵥ axisC G = 0 := by
  rw [response,axisC_eq,add_dotProduct,smul_dotProduct,smul_dotProduct,
    dot_self_cross,dot_cross_self,smul_zero,smul_zero,zero_add]

lemma response_ne (s : Sheet G) (hw : Isotropic w) : response s w ≠ 0 := by
  intro he
  have hn : axisC G ≠ 0 := fun h => s.regular (by rw [h,zero_dotProduct])
  rw [axisC_eq] at hn
  rw [response] at he
  rcases s.visible hw with hh|hh
  · have hz := congrArg (fun U => U ⨯₃ gradC (G 1)) he
    simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,cross_self,
      smul_zero,add_zero,map_zero,LinearMap.zero_apply] at hz
    exact smul_ne_zero hh hn hz
  have hz := congrArg (fun U => gradC (G 0) ⨯₃ U) he
  simp only [map_add,map_smul,cross_self,smul_zero,zero_add,map_zero] at hz
  exact smul_ne_zero hh hn hz

def Balanced (s : Sheet G) (w : Direction) := response s w ⬝ᵥ star w = 0

lemma balance_iff (s : Sheet G) (w : Direction) :
    Balanced s w ↔
    (ev s.u * J w 1 (G 0) + ev s.v * J w 1 (G 1)) * star (J w 1 (G 0)) +
    (ev s.v * J w 1 (G 0) + ev s.r * J w 1 (G 1)) * star (J w 1 (G 1)) = 0 := by
  rw [Balanced,response_dot,s.m_first,s.l_first,reflected_J,reflected_J]

end Heat.Helmholtz.Invertible
