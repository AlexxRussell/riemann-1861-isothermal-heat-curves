module

public import Heat.Helmholtz.ConicMoving

@[expose] public section

/-! Real orthogonal frames and the first two complex jets. -/

noncomputable section
namespace Heat.Helmholtz.Conic
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line


variable {p u v : Point} {w : Direction}

def ray (u v : Point) : Direction := fun i => leg u v (axis i)

lemma ray_apply (u v : Point) (i : Fin 3) :
    ray u v i = ((u i : ℝ) : ℂ) + Complex.I * ((v i : ℝ) : ℂ) := by
  simp only [ray,leg,dotProduct_comm (axis _),dot_axis]

lemma ray_real (u v : Point) :
    (ray u v ⬝ᵥ ray u v).re = u ⬝ᵥ u - v ⬝ᵥ v := by
  simp [dotProduct,Fin.sum_univ_three,ray_apply]
  ring

lemma ray_imag (u v : Point) : (ray u v ⬝ᵥ ray u v).im = 2 * (u ⬝ᵥ v) := by
  simp [dotProduct,Fin.sum_univ_three,ray_apply]
  ring

lemma isotropic_ray (h : Symbol.IsNull u v) : Isotropic (ray u v) := by
  constructor
  · intro he
    apply h.2.2
    funext i
    have hi := congrArg Complex.im (congrFun he i)
    simpa [ray_apply] using hi
  apply Complex.ext <;> simp only [ray_real,ray_imag,h.1,h.2.1,sub_self,mul_zero,Complex.zero_re,Complex.zero_im]

lemma Isotropic.ray (h : Isotropic w) : ∃ u v, Symbol.IsNull u v ∧ w = Conic.ray u v := by
  let u : Point := fun i => (w i).re
  let v : Point := fun i => (w i).im
  have hr : w = Conic.ray u v := by
    funext i
    rw [ray_apply]
    exact (Complex.re_add_im _).symm.trans (by rw [mul_comm])
  have he : u ⬝ᵥ u = v ⬝ᵥ v := by
    have hz := ray_real u v
    rw [← hr,h.2,Complex.zero_re] at hz
    exact sub_eq_zero.mp hz.symm
  refine ⟨u,v,⟨?_,he,?_⟩,hr⟩
  · have hz := ray_imag u v
    rw [←hr,h.2,Complex.zero_im] at hz
    exact (mul_eq_zero.mp hz.symm).resolve_left (by norm_num)
  intro hv
  have hu : u = 0 := by
    by_contra hn
    rw [hv,dotProduct_zero] at he
    exact (dot_pos hn).ne' he
  apply h.1
  rw [hr,hv,hu]
  funext i
  simp [ray_apply]

lemma first_ray (u v : Point) (f : germs p) : J (ray u v) 1 f = ell u v f := by
  simpa only [J,ray] using ell_axis u v f

lemma second_ray (u v : Point) (f : germs p) : J (ray u v) 2 f = Line.square u v f := by
  rw [J]
  simp only [first_ray]
  exact square_axis u v f

end Heat.Helmholtz.Conic
