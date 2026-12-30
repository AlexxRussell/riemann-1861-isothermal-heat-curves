module

public import Heat.Normal.Cubic
public import Mathlib.Analysis.Matrix.Spectrum

@[expose] public section

/-! Real symmetric diagonalization and the induced coordinate change on forms. -/

noncomputable section
namespace Heat.Normal
open MvPolynomial Matrix

lemma lin_product {K : Type} [CommRing K] (A B : Mat K) (i : Ix) :
    lin (A*B) i = ∑ j, C (A i j)*lin B j := by
  simp only [lin,Matrix.mul_apply,map_sum,map_mul,Finset.mul_sum,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]

lemma rotate_Q {K : Type} [CommRing K] (A M : Mat K) :
    rotate A (Q M) = Q (Aᵀ * M * A) := by
  have e (i : Ix) : rotate A (X i) = lin A i := MvPolynomial.aeval_X _ _
  rw [Matrix.mul_assoc,Q,Q,map_sum]
  simp only [map_mul,e,rotate_lin,lin_product Aᵀ,transpose_apply,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [lin,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma spectral {M : Mat ℝ} (h : Sym M) :
    ∃ (A : Mat ℝ) (u : Ix → ℝ), Orth A ∧ Aᵀ * M * A = diagonal u := by
  have hm : M.IsHermitian := isHermitian_iff_isSymm.mpr (by ext i j; exact h j i)
  let U := hm.eigenvectorUnitary
  have he : star (U : Mat ℝ) = (U : Mat ℝ)ᵀ := conjTranspose_eq_transpose_of_trivial _
  refine ⟨U,hm.eigenvalues,?_,?_⟩
  · rw [Orth,← he]
    exact Unitary.coe_mul_star_self _
  · rw [← he]
    have e := hm.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at e
    simpa [U,Function.comp_def] using e

def D (a b c : ℝ) : Poly := C a*x^2 + C b*y^2 + C c*z^2
def axialQ (a b : ℝ) : Poly := C a*ρ + C b*z^2

lemma diag_D (u : Ix → ℝ) : Q (diagonal u) = D (u 0) (u 1) (u 2) := by
  simp [Q,lin,D,x,y,z,Fin.sum_univ_three]
  ring

lemma axial_D (a b : ℝ) : axialQ a b = D a a b := by
  rw [axialQ,D,ρ,mul_add]

lemma radial_D (a : ℝ) : C a * R = D a a a := by
  rw [← axial_D,R,axialQ,mul_add]

lemma diagonalize {q : Poly} (h : q.IsHomogeneous 2) :
    ∃ (A : Mat ℝ) (a b c : ℝ), Orth A ∧ rotate A q = D a b c := by
  obtain ⟨A,u,ha,he⟩ := spectral (Hess_sym q)
  exact ⟨A,u 0,u 1,u 2,ha,by rw [← Q_Hess h,rotate_Q,he,diag_D]⟩

def cyc : Mat ℝ := !![0,1,0; 0,0,1; 1,0,0]

lemma cyc_orth : Orth cyc := by
  ext i j
  simp only [Matrix.mul_apply,transpose_apply]
  fin_cases i <;> fin_cases j <;> norm_num [cyc,Fin.sum_univ_three]

lemma rotate_cyc (a b c : ℝ) : rotate cyc (D a b c) = D c a b := by
  simp [D,rotate,x,y,z,lin,cyc,Fin.sum_univ_three]
  ring

lemma rotate_cyc' (a b c : ℝ) : rotate (cyc*cyc) (D a b c) = D b c a := by
  rw [← rotate_mul,rotate_cyc,rotate_cyc]

lemma rotate_axial (q : Poly) (h : q.IsHomogeneous 2) :
    (∃ (A : Mat ℝ) (a b : ℝ), Orth A ∧ rotate A q = axialQ a b) ∨
    ∃ (A : Mat ℝ) (a b c : ℝ), Orth A ∧ a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
      a ≠ 0 ∧ b ≠ 0 ∧ rotate A q = D a b c := by
  obtain ⟨A,a,b,c,ha,he⟩ := diagonalize h
  by_cases h₁ : a = b
  · exact Or.inl ⟨A,a,c,ha,by rw [he,h₁,axial_D]⟩
  by_cases h₂ : b = c
  · exact Or.inl ⟨A*(cyc*cyc),b,a,ha.mul (cyc_orth.mul cyc_orth),
      by rw [← rotate_mul,he,rotate_cyc',h₂,axial_D]⟩
  by_cases h₃ : a = c
  · exact Or.inl ⟨A*cyc,a,b,ha.mul cyc_orth,by rw [← rotate_mul,he,rotate_cyc,h₃,axial_D]⟩
  right
  by_cases h₄ : a = 0
  · exact ⟨A*(cyc*cyc),b,c,a,ha.mul (cyc_orth.mul cyc_orth),h₂,(Ne.symm h₃),(Ne.symm h₁),
      h₄ ▸ (Ne.symm h₁),h₄ ▸ (Ne.symm h₃),by rw [← rotate_mul,he,rotate_cyc']⟩
  by_cases h₅ : b = 0
  · exact ⟨A*cyc,c,a,b,ha.mul cyc_orth,(Ne.symm h₃),h₁,(Ne.symm h₂),h₅ ▸ (Ne.symm h₂),h₄,
      by rw [← rotate_mul,he,rotate_cyc]⟩
  exact ⟨A,a,b,c,ha,h₁,h₂,h₃,h₄,h₅,he⟩

end Heat.Normal
