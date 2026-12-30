module

public import Heat.Normal.Pencils

@[expose] public section

/-! The spherical, binary and axial branches, and harmonic factors in family five. -/

noncomputable section
namespace Heat.Normal
open MvPolynomial Matrix

def x : Poly := X 0
def y : Poly := X 1
def z : Poly := X 2
def ρ : Poly := x^2 + y^2
def R : Poly := ρ + z^2
def Axy : Mat ℝ := diagonal ![1,1,0]
def Az : Mat ℝ := diagonal ![0,0,1]

def Solid (n : ℕ) (f : Poly) : Prop := f.IsHomogeneous n ∧ L f = 0

def Planar (n : ℕ) (f : Poly) : Prop := Solid n f ∧ pderiv 2 f = 0

lemma proj_xy : Proj Axy := by
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [Axy]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Axy]

lemma proj_z : Proj Az := by
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [Az]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Az]

lemma proj_id : Proj (1 : Mat ℝ) := by
  refine ⟨fun i j => ?_, one_mul _⟩
  simp [Matrix.one_apply, eq_comm]

lemma Qxy : Q Axy = ρ := by
  simp [Q, Axy, lin, Fin.sum_univ_three, Matrix.diagonal_apply, ρ, x, y, sq]

lemma Qz : Q Az = z^2 := by
  simp [Q, Az, lin, Fin.sum_univ_three, Matrix.diagonal_apply, z, sq]

lemma Qid : Q (1 : Mat ℝ) = R := by
  simp [Q, lin, Fin.sum_univ_three, Matrix.one_apply, R, ρ, x, y, z, sq]

lemma L_commute (i : Ix) (f : Poly) : pderiv i (L f) = L (pderiv i f) := by
  have e (j : Ix) :
      pderiv i (pderiv j (pderiv j f)) = pderiv j (pderiv j (pderiv i f)) := by
    rw [Heat.mixed i j, Heat.mixed i j f]
  simp only [L, map_add, e]

theorem binary {v : Poly} (h : pderiv 2 v = 0) : Admissible v := by
  have hp : pderiv 2 (L v) = 0 := by rw [L_commute, h, L_zero]
  have hq : pderiv 2 (L (L v)) = 0 := by rw [L_commute, hp, L_zero]
  simp [Admissible, J, h, hp, hq]

theorem axial (a b c d : ℝ) :
    Admissible (C a * ρ^3 + C b * (ρ^2 * z^2) +
      C c * ((z^2)^2 * ρ) + C d * (z^2)^3) := by
  have orth : Axy*Az + Az*Axy = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Axy, Az]
  rw [← Qxy, ← Qz]
  exact axial_family Axy Az a b c d proj_xy proj_z orth

lemma G_R {p : Poly} {n : ℕ} (hp : p.IsHomogeneous n) : G R p = C (2*n : ℝ) * p := by
  have e := hp.sum_X_mul_pderiv
  rw [Fin.sum_univ_three, nsmul_eq_mul] at e
  rw [← Qid]
  simp only [G, dQ _ proj_id.1]
  simp [lin, Matrix.one_apply, map_ofNat]
  linear_combination 2 * e

lemma G_z (p : Poly) : G z p = pderiv 2 p := by simp [G, z]

lemma G_rho {p : Poly} {n : ℕ} (hp : p.IsHomogeneous n) :
    G ρ p = C (2*n : ℝ) * p - 2 * z * pderiv 2 p := by
  have e := G_R hp
  rw [R, G_add, G_sq, G_z] at e
  exact eq_sub_of_add_eq e

lemma L_R : L R = C (6 : ℝ) := by
  rw [← Qid, LQ _ proj_id.1]
  norm_num [tr]

lemma L_rho : L ρ = C (4 : ℝ) := by
  rw [← Qxy, LQ _ proj_xy.1]
  norm_num [tr, Axy]

lemma L_z : L z = 0 := by simp [L, z]

lemma L_zH {p : Poly} {n : ℕ} (hp : Planar n p) : L (z*p) = 0 := by
  rw [L_mul, L_z, G_z, hp.2, hp.1.2]
  ring

lemma d_zH {p : Poly} {n : ℕ} (hp : Planar n p) : pderiv 2 (z*p) = p := by
  rw [pderiv_mul, hp.2]
  simp [z]

lemma L_RK {p : Poly} (hp : Solid 4 p) : L (R*p) = C (22 : ℝ) * p := by
  rw [L_mul, L_R, G_R hp.1, hp.2]
  norm_num [map_ofNat]
  ring

theorem first_harmonics {p q : Poly} (hp : Solid 6 p) (hq : Solid 4 q) :
    Admissible (p + R*q) := by
  apply biharmonic
  rw [L_add, hp.2, zero_add, L_RK hq, L_scale, hq.2, mul_zero]

theorem harmonic_factor (M : Mat ℝ) (hM : Proj M) (a d : ℝ) (p : Poly)
    (hp : L p = 0) (hg : G (Q M) p = C d * p) :
    Admissible (Q M * (C a * Q M^2 + p)) := by
  have h : Chain (Q M) p (Q M * p) := by
    have e : L (Q M*p) = C (2*tr M+2*d) * p := by
      rw [L_mul, LQ _ hM.1, hp, hg]
      simp only [map_mul, map_add, map_ofNat]
      ring
    have hx := Two.left (Q M) p
    have hy := Two.right (Q M) p
    unfold Chain
    rw [e, L_scale, hp, mul_zero]
    exact ⟨hx.mul hy, hy.scale _, Two.zero _ _⟩
  rw [show Q M * (C a * Q M^2 + p) = C a * Q M^3 + Q M*p by ring]
  exact (((projection_chain M hM p).scale a).add h).sound

theorem spherical (a : ℝ) {p : Poly} (hp : Solid 4 p) :
    Admissible (R * (C a * R^2 + p)) := by
  rw [← Qid]
  apply harmonic_factor _ proj_id a (2*↑(4 : ℕ)) _ hp.2
  rw [Qid, G_R hp.1]

theorem planar_four (a : ℝ) {p : Poly} (hp : Planar 4 p) :
    Admissible (z^2 * (C a * z^4 + p)) := by
  rw [show z^4 = (z^2)^2 by ring, ← Qz]
  apply harmonic_factor _ proj_z a 0 _ hp.1.2
  rw [Qz, G_sq, G_z, hp.2]
  simp

theorem planar_three (a : ℝ) {p : Poly} (hp : Planar 3 p) :
    Admissible (z^3 * (C a * z^3 + p)) := by
  rw [show z^3 * (C a * z^3 + p) = z^2 * (C a * (z^2)^2 + z*p) by ring, ← Qz]
  apply harmonic_factor _ proj_z a 2 _ (L_zH hp)
  rw [Qz, G_sq, G_z, d_zH hp]
  norm_num [map_ofNat]
  ring

theorem axial_three (a : ℝ) {p : Poly} (hp : Planar 3 p) :
    Admissible (ρ * (C a * ρ^2 + z*p)) := by
  rw [← Qxy]
  apply harmonic_factor _ proj_xy a 6 _ (L_zH hp)
  have hh : (z*p).IsHomogeneous 4 := (isHomogeneous_X ℝ (2 : Ix)).mul hp.1.1
  rw [Qxy, G_rho hh, d_zH hp]
  norm_num [map_ofNat]
  ring

end Heat.Normal
