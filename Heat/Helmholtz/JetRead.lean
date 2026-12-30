module

public import Heat.Helmholtz.JetMarked

@[expose] public section

/-! Each additional marked-root equation annihilates a polynomial multiplier and its conjugate counterpart. -/

noncomputable section
namespace Heat.Helmholtz.ScalarJet
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs atPoint diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line


open Conic Polynomial
open scoped Polynomial


variable {p : Point} {n : ℕ} {ι : Type*} {L : RingC →ₗ[ℂ] ℂ}
  {U : ι → germs p} {q : ι → RingC} {u : ι → GA p}
variable [Fintype ι]

def key (q : ι → RingC) (u : ι → GA p) := ∑ i, C (read p (u i)) * q i

lemma combine_split (u : ι → GA p) (U : ι → germs p) :
    combine u U = lift p (terms (fun i => (u i).re) U) +
      QuadraticAlgebra.omega * lift p (terms (fun i => (u i).im) U) := by
  simp only [combine,terms,map_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply QuadraticAlgebra.ext <;>
    simp only [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,
      QuadraticAlgebra.re_add,QuadraticAlgebra.im_add,QuadraticAlgebra.re_omega,
      QuadraticAlgebra.im_omega,lift_re,lift_im] <;> ring

lemma key_split (q : ι → RingC) (u : ι → GA p) :
    key q u = restrictSymbol q (fun i => (u i).re) +
      C Complex.I * restrictSymbol q (fun i => (u i).im) := by
  simp only [key,restrictSymbol,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hh : read p (u i) = ev (u i).re + Complex.I * ev (u i).im := by
    apply Complex.ext <;> simp [ev]
  rw [hh,map_add,map_mul]
  ring

lemma combine_star (u : ι → GA p) (U : ι → germs p) :
    combine (fun i => star (u i)) U = star (combine u U) := by
  have hh (t : germs p) : star (lift p t) = lift p t := by
    apply QuadraticAlgebra.ext <;> simp
  simp only [combine,star_sum,star_mul,hh,mul_comm]

lemma Block.killC (h : Block L n U q) (ha : combine u U ∈ cvanish p n)
    (T : RingC) (ht : T.natDegree ≤ 2*n) :
    L (T * key q u) = 0 := by
  rw [combine_split,c_parts] at ha
  simp only [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,
    QuadraticAlgebra.re_add,QuadraticAlgebra.im_add,QuadraticAlgebra.re_omega,
    QuadraticAlgebra.im_omega,lift_re,lift_im,zero_mul,mul_zero,add_zero,zero_add,one_mul] at ha
  rw [key_split,mul_add,map_add,h.kill ha.1 _ ht,mul_left_comm T,
    ←smul_eq_C_mul,map_smul,h.kill ha.2 _ ht,smul_zero,add_zero]

lemma Block.killStar (h : Block L n U q) (ha : combine u U ∈ cvanish p n)
    (T : RingC) (ht : T.natDegree ≤ 2*n) :
    L (T * key q (fun i => star (u i))) = 0 :=
  h.killC (by rw [combine_star]; exact c_star ha) T ht

end Heat.Helmholtz.ScalarJet
