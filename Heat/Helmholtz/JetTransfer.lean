module

public import Heat.Helmholtz.JetRepresent

@[expose] public section

/-! Lift a branch of polynomial roots to identities in the complexified analytic germ ring. -/

noncomputable section
namespace Heat.Helmholtz.ScalarJet
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs atPoint diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line


open Conic Polynomial
open scoped Polynomial


variable {p : Point} {F : Point → ℂ} {z : GA p} {ι : Type*}

def Coherent (c : RingC) (q : ι → RingC) (Q : ι → Polynomial (GA p)) :=
  ∀ i, (c * q i).map (solid p) = Q i

lemma basic_coherent (p : Point) : Coherent 2 coord (ell p) := by
  intro i
  rw [←map_ell p i]
  have ho : solid p (read p QuadraticAlgebra.omega) = QuadraticAlgebra.omega := by
    apply QuadraticAlgebra.ext
    · change const p (evaluate p (0:germs p)) = 0
      rw [map_zero,map_zero]
    change const p (evaluate p (1:germs p)) = 1
    rw [map_one,map_one]
  fin_cases i
  · change ((1-Polynomial.X^2 : Polynomial (GA p)).map (read p)).map (solid p) = 1-Polynomial.X^2
    simp
  · change ((C QuadraticAlgebra.omega*(1+Polynomial.X^2) : Polynomial (GA p)).map (read p)).map (solid p) =
      C QuadraticAlgebra.omega*(1+Polynomial.X^2)
    simp [ho]
  change ((2*Polynomial.X : Polynomial (GA p)).map (read p)).map (solid p) = 2*Polynomial.X
  simp

lemma Coherent.grow {q : ι → RingC} {Q : ι → Polynomial (GA p)} {c : RingC}
    (h : Coherent c q Q) : Coherent (2*c) (extend q) (ScalarJet.grow Q) := by
  rintro ⟨i,j⟩
  rw [extend,show 2*c*(coord j*q i)=2*coord j*(c*q i) from by ring,Polynomial.map_mul,
    basic_coherent p j,h i]
  rfl

lemma Coherent.derivative {q : ι → RingC} {Q : ι → Polynomial (GA p)} {c : ℂ}
    (h : Coherent (C c) q Q) :
    Coherent (C c) (fun i => (q i).derivative) (fun i => (Q i).derivative) := by
  intro i
  dsimp only
  rw [←derivative_C_mul,←derivative_map,h i]

lemma coherent_quad (p : Point) : Coherent (C 4) (extend coord) (grow (ell p)) := by
  rw [map_ofNat,show (4:RingC) = 2*2 from by norm_num]
  exact (basic_coherent p).grow

lemma coherent_cube (p : Point) :
    Coherent (C 8) (extend (extend coord)) (grow (grow (ell p))) := by
  rw [map_ofNat,show (8:RingC) = 2*(2*2) from by norm_num]
  exact (basic_coherent p).grow.grow

lemma transfer [Fintype ι] {A : ι → Scalar} {U : ι → germs p} {q : ι → RingC}
    {Q : ι → Polynomial (GA p)} {c : ℂ}
    (h : Realizes A U) (hf : Uses z F) (hc : Coherent (C c) q Q)
    (he : ∀ᶠ y in 𝓝 p, (varying q A y).eval (F y) = 0) :
    (contract Q U).eval z = 0 := by
  rw [eval_contract]
  have ha (i : ι) : Uses (lift p (U i) * act Q z i)
      (fun y => (A i y : ℂ) * (C c * q i).eval (F y)) := by
    obtain ⟨hi,hU⟩ := h i
    rw [hU,act,←hc i]
    exact (Uses.lift hi).mul (hf.poly _)
  apply (Uses.sum ha).eq_zero
  filter_upwards [he] with y hy
  change evalRingHom (F y) (∑ i, C (A i y : ℂ) * q i) = 0 at hy
  simp only [map_sum,coe_evalRingHom,eval_mul,eval_C] at hy
  rw [←mul_zero c,←hy,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [eval_mul,eval_C,mul_left_comm]

end Heat.Helmholtz.ScalarJet
