module

public import Heat.Normal.Harmonics

@[expose] public section

/-! The two remaining weighted identities, including coincident eigenvalues. -/

noncomputable section
namespace Heat.Normal
open MvPolynomial

@[local simp] private lemma pderiv_num (i : Ix) (n : ℕ) [n.AtLeastTwo] :
    pderiv i (ofNat(n) : Poly) = 0 := (pderiv i).map_natCast n

def q5 : Poly := ρ + 2*z^2

def fifth (a : ℝ) (H : Poly) : Poly := q5 * (C a * (3*ρ^2 + 2*q5^2) + H)

def q6 (t j : ℝ) : Poly := C (1+t) * x^2 + C (1-t) * y^2 + C j * z^2

def tail6 (t k : ℝ) : Poly :=
  C (12*(1-t^2)) * (x^2*y^2) + C k * z^4

def sixth (t j : ℝ) : Poly :=
  q6 t j * (q6 t j ^ 2 + tail6 t (if j = 1 then 2 else 0))

lemma L_q5 : L q5 = C (8 : ℝ) := by
  norm_num [map_ofNat, L, q5, ρ, x, y, z, pderiv_pow, pderiv_mul]

lemma G_q5 {H : Poly} (h : Planar 4 H) : G q5 H = C (8 : ℝ) * H := by
  rw [q5, two_mul, G_add, G_add, G_sq, G_z, G_rho h.1.1, h.2]
  norm_num

lemma L_q5H {H : Poly} (h : Planar 4 H) : L (q5*H) = C (24 : ℝ) * H := by
  rw [L_mul, L_q5, G_q5 h, h.1.2]
  norm_num [map_ofNat]
  ring

lemma L_q5_square : L (3*ρ^2 + 6*q5^2) = C (192 : ℝ) * q5 := by
  norm_num [map_ofNat, L, q5, ρ, x, y, z, pderiv_pow, pderiv_mul]
  ring

lemma L_q5_cubic :
    L (q5 * (3*ρ^2 + 2*q5^2)) = C (24 : ℝ) * (3*ρ^2 + 6*q5^2) := by
  norm_num [map_ofNat, L, q5, ρ, x, y, z, pderiv_pow, pderiv_mul]
  ring

theorem fifth_family (a : ℝ) {H : Poly} (h : Planar 4 H) : Admissible (fifth a H) := by
  have e : L (fifth a H) =
      C (24 : ℝ) * (C a * (3*ρ^2 + 6*q5^2) + H) := by
    rw [show fifth a H = C a * (q5 * (3*ρ^2 + 2*q5^2)) + q5*H by unfold fifth; ring,
      L_add, L_scale, L_q5_cubic, L_q5H h]
    ring
  apply ruleFive (Q := q5) (1/24) (-4*a) (4608*a)
  · rw [e]
    unfold fifth
    have h24 : C (1/24 : ℝ) * C 24 = (1 : Poly) := by
      rw [← map_mul]
      norm_num
    rw [map_mul C (-4) a]
    simp only [map_neg, map_ofNat] at h24 ⊢
    linear_combination -(q5 * (C a * (3*ρ^2 + 6*q5^2) + H)) * h24
  · rw [e, L_scale, L_add, L_scale, L_q5_square, h.1.2]
    simp only [map_mul, map_ofNat]
    ring

lemma L_q6_cube (t j : ℝ) :
    L (q6 t j ^ 3) =
      C (6*(2+j)) * q6 t j ^ 2 +
        24 * q6 t j * (C ((1+t)^2) * x^2 + C ((1-t)^2) * y^2 + C (j^2) * z^2) := by
  rw [L_cube]
  norm_num [map_ofNat, q6, x, y, z, L, G, pderiv_pow, pderiv_mul]
  ring

lemma L_q6_tail (t j k : ℝ) :
    L (q6 t j * tail6 t k) =
      C (2*(2+j)) * tail6 t k +
      C (16 * (12*(1-t^2))) * (x^2*y^2) + C (16*j*k) * z^4 +
      q6 t j * (C (24*(1-t^2)) * ρ + C (12*k) * z^2) := by
  rw [L_mul]
  norm_num [map_ofNat, q6, tail6, ρ, x, y, z, L, G, pderiv_pow, pderiv_mul]
  ring

lemma L_sixth (t j : ℝ) (hj : j = 1 ∨ j = 2) :
    L (sixth t j) =
      C (20+2*j) * (3*q6 t j ^ 2 + tail6 t (if j = 1 then 2 else 0)) := by
  rw [sixth, mul_add, ← pow_succ', L_add, L_q6_cube, L_q6_tail]
  rcases hj with rfl | rfl <;> norm_num [map_ofNat, q6, tail6, ρ] <;> ring

lemma L_sixth_inner (t j : ℝ) (hj : j = 1 ∨ j = 2) :
    L (3*q6 t j ^ 2 + tail6 t (if j = 1 then 2 else 0)) =
      C (12*(6+j)) * q6 t j := by
  rcases hj with rfl | rfl <;>
    norm_num [map_ofNat, q6, tail6, x, y, z, L, pderiv_pow, pderiv_mul] <;> ring

theorem sixth_family (t j : ℝ) (hj : j = 1 ∨ j = 2) : Admissible (sixth t j) := by
  apply ruleFive (Q := q6 t j) (1/(20+2*j)) (-2) ((20+2*j)*(12*(6+j)))
  · rw [L_sixth t j hj]
    have h : 20+2*j ≠ 0 := by rcases hj with rfl | rfl <;> norm_num
    have e : C (1/(20+2*j)) * C (20+2*j) = (1 : Poly) := by
      rw [← map_mul, div_mul_cancel₀ _ h, map_one]
    unfold sixth
    rw [map_neg, map_ofNat]
    linear_combination -(q6 t j * (3*q6 t j ^ 2 + tail6 t (if j = 1 then 2 else 0))) * e
  · rw [L_sixth t j hj, L_scale, L_sixth_inner t j hj, ← mul_assoc, ← map_mul]

end Heat.Normal
