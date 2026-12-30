module

public import Heat.Flows.FieldMoments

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


open Frobenius FiniteHeat
variable {d : P} {l : Form} {u w : Vec} {N : Space} {T S : PolyMatrix} {J K : Segment}


lemma shift (hd : d ≠ 0) (h : Killed N d l) (x : Vec) :
    moments l d.natDegree ((Polynomial.X : P) • x) =
      Cyclic.companion (signs d) (moments l d.natDegree x) := by
  funext i
  change l ((Polynomial.X ^ i.val : P) • ((Polynomial.X : P) • x)) =
    if hk : i.val + 1 < d.natDegree then moments l d.natDegree x ⟨i.val+1,hk⟩
    else ∑ j, signs d j * moments l d.natDegree x j
  rw [←mul_smul,←pow_succ]
  split
  · rfl
  rw [show i.val + 1 = d.natDegree by omega,recurrence hd h]

lemma degree_lower (hd : d ≠ 0) (h : Killed N d l) (hn : wronskian u w l ≠ 0) :
    2 ≤ d.natDegree := by
  by_contra! he
  have hr (x : Vec) := annihilate h x
  have ht := leadingCoeff_ne_zero.mpr hd
  apply hn
  unfold wronskian
  apply mul_left_cancel₀ ht
  rw [mul_zero]
  rcases (show d.natDegree = 0 ∨ d.natDegree = 1 by omega) with hk|hk
  · simp only [hk,Finset.range_zero,Finset.sum_empty,zero_add,pow_zero,one_smul] at hr
    linear_combination l ((Polynomial.X : P) • w) * hr u - l ((Polynomial.X : P) • u) * hr w
  simp only [hk,Finset.range_one,Finset.sum_singleton,pow_zero,one_smul,pow_one] at hr
  linear_combination l u * hr w - l w * hr u

end Field
end Spectral
end Heat.Flows
