module

public import Heat.Helmholtz.InversePolar

@[expose] public section

/-! An exceptional null line is impossible when the graph Hessian is definite. -/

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


lemma positive_squares {x y : ℂ} {d : ℝ} (hd : 0 < d)
    (h : x * star x + (d:ℂ) * (y * star y) = 0) : y = 0 := by
  rw [Complex.star_def,Complex.mul_conj,Complex.mul_conj,
    ←Complex.ofReal_mul,←Complex.ofReal_add,Complex.ofReal_eq_zero] at h
  by_contra hn
  exact (add_pos_of_nonneg_of_pos (Complex.normSq_nonneg x)
    (mul_pos hd (Complex.normSq_pos.mpr hn))).ne' h

lemma definite {A B C : ℝ} {x y : ℂ} (hd : 0 < A*C-B^2)
    (h : ((A:ℂ)*x + (B:ℂ)*y)*star x + ((B:ℂ)*x + (C:ℂ)*y)*star y = 0) :
    x = 0 ∧ y = 0 := by
  constructor
  · apply positive_squares (x := (B:ℂ)*x+(C:ℂ)*y) hd
    simp only [star_add,star_mul,Complex.star_def,Complex.conj_ofReal,Complex.ofReal_sub,
      Complex.ofReal_mul,Complex.ofReal_pow]
    simp only [Complex.star_def] at h
    linear_combination (C:ℂ) * h
  apply positive_squares (x := (A:ℂ)*x+(B:ℂ)*y) hd
  simp only [star_add,star_mul,Complex.star_def,Complex.conj_ofReal,Complex.ofReal_sub,
    Complex.ofReal_mul,Complex.ofReal_pow]
  simp only [Complex.star_def] at h
  linear_combination (A:ℂ) * h

lemma unbalanced (hs : 0 < s.det) (hw : Isotropic w) : ¬ Balanced s w := by
  intro he
  have hh := definite hs ((balance_iff s w).mp he)
  exact (base_ne s.regular hw).elim (fun h => h hh.1) (fun h => h hh.2)

end Heat.Helmholtz.Invertible
