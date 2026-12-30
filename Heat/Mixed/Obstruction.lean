module

public import Heat.Mixed.Trace

@[expose] public section

/-! Three distinct nonzero eigenvalues exclude nonzero forcing. We use
homogeneous symmetric identities, so no division by the Euler weight is
needed. The final divided difference is a sum of squares. -/

noncomputable section
namespace Heat.Normal.TraceEq

variable {w x y z K : ℝ}

lemma product_line (e : TraceEq w x y z K) (f : TraceEq w y z x K) (g : TraceEq w z x y K)
    (h : x ≠ y) {U V E : ℝ} (hu : U = (x+y)*(y+z)*(z+x))
    (hv : V = (w+x)*(w+y)*(w+z)) (he : E = x*y*z) :
    7*U/V * (w+z) = 3*U/(2*E)*z + x+y := by
  have hx := e.self
  have hy := f.self
  have hz := g.self
  have hxz := e.right
  have hyz := f.left
  have h₁ := e.nonzero
  have h₂ := f.nonzero
  have h₃ := g.nonzero
  calc
    _ = U * (7/((w+x)*(w+y))) := by rw [hv]; field_simp
    _ = U * (3/(2*x*y) + 1/((x+z)*(y+z))) := by rw [e.pair f h]
    _ = _ := by
      rw [he,mul_add,add_assoc]
      congr 1
      · field_simp
      · rw [hu,add_comm z x]; field_simp

lemma symmetric_relations {A B E U V t : ℝ}
    (hU : U = A*B-E) (hV : V = w^3+A*w^2+B*w+E)
    (hu : U ≠ 0) (he : E ≠ 0) (hA : A = t*w)
    (h₁ : 2*(t+1)*E = 3*U) (h₂ : t*V = 7*U) :
    w ≠ 0 ∧ 3*E = A*w^2 ∧ 9*B = 2*A*w + 5*w^2 := by
  have ht : t ≠ 0 := by
    intro h; rw [h,zero_mul] at h₂
    exact mul_ne_zero (by norm_num : (7:ℝ) ≠ 0) hu h₂.symm
  have ht' : t+1 ≠ 0 := by
    intro h; rw [h,mul_zero,zero_mul] at h₁
    exact mul_ne_zero (by norm_num : (3:ℝ) ≠ 0) hu h₁.symm
  rw [hA] at hU hV ⊢
  have hB : 3*t*w*B = (2*t+5)*E := by linear_combination -3*hU - h₁
  have hE : t*w^3 = 3*E := by
    apply mul_left_cancel₀ ht'
    linear_combination h₂ - t*hV - hB/3 - 7*h₁/3
  have hw : w ≠ 0 := by
    intro h; rw [h,zero_pow (by decide : 3 ≠ 0),mul_zero] at hE
    exact mul_ne_zero (by norm_num : (3:ℝ) ≠ 0) he hE.symm
  refine ⟨hw,by linear_combination -hE,?_⟩
  apply mul_left_cancel₀ (mul_ne_zero ht hw)
  linear_combination 3*hB - (2*t+5)*hE

lemma cubic_root {A B E : ℝ} (hB : 9*B = 2*A*w+5*w^2) (hE : 3*E = A*w^2)
    (h : x^3 - A*x^2 + B*x - E = 0) :
    A*(9*x^2 - 2*w*x + 3*w^2) = x*(9*x^2 + 5*w^2) := by
  linear_combination -9*h + x*hB - 3*hE

lemma unique_root {A : ℝ} (hw : w ≠ 0)
    (hx : A*(9*x^2 - 2*w*x + 3*w^2) = x*(9*x^2 + 5*w^2))
    (hy : A*(9*y^2 - 2*w*y + 3*w^2) = y*(9*y^2 + 5*w^2)) :
    x = y := by
  have hpos : 0 < (9*x*y-w*(x+y))^2 + 16*w^2*(x^2+y^2) + 10*w^2*(x-y)^2 + 15*w^4 := by
    positivity
  apply sub_eq_zero.mp
  apply mul_right_cancel₀ hpos.ne'
  rw [zero_mul]
  linear_combination (9*x^2-2*w*x+3*w^2)*hy - (9*y^2-2*w*y+3*w^2)*hx

theorem collision (e : TraceEq w x y z K) (f : TraceEq w y z x K) (g : TraceEq w z x y K)
    (hxy : x ≠ y) (hyz : y ≠ z) : x = z := by
  let A := x+y+z
  let B := x*y+y*z+z*x
  let E := x*y*z
  let U := (x+y)*(y+z)*(z+x)
  let V := (w+x)*(w+y)*(w+z)
  let t := 7*U/V
  have hu : U ≠ 0 := mul_ne_zero (mul_ne_zero e.left f.left) g.left
  have hv : V ≠ 0 := mul_ne_zero (mul_ne_zero e.nonzero f.nonzero) g.nonzero
  have he : E ≠ 0 := mul_ne_zero (mul_ne_zero e.self f.self) g.self
  by_contra hne
  have hz : t*(w+z) = 3*U/(2*E)*z + x+y := e.product_line f g hxy rfl rfl rfl
  have hx : t*(w+x) = 3*U/(2*E)*x + y+z :=
    f.product_line g e hyz (by unfold U; ring) (by unfold V; ring) (by unfold E; ring)
  have h : t+1 = 3*U/(2*E) := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr hne)
    linear_combination hx - hz
  have hA : A = t*w := by unfold A; linear_combination z*h - hz
  have h₁ : 2*(t+1)*E = 3*U := by
    rw [h,mul_right_comm,mul_comm,div_mul_cancel₀ _ (mul_ne_zero two_ne_zero he)]
  have h₂ : t*V = 7*U := div_mul_cancel₀ _ hv
  obtain ⟨hw,hE,hB⟩ := symmetric_relations (A := A) (B := B) (E := E) (w := w)
    (by unfold U A B E; ring) (by unfold V A B E; ring) hu he hA h₁ h₂
  exact hne (unique_root hw (cubic_root hB hE (by unfold A B E; ring))
    (cubic_root hB hE (by unfold A B E; ring)))

end Heat.Normal.TraceEq

namespace Heat.Normal

theorem Rows.zero_forcing {a b c s u d A B E P Q R' : ℝ} (r : Rows a b c s u d A B E P Q R')
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) : d = 0 := by
  by_contra hd
  have h := (r.x.trace_eq hd ha hb hc).collision (r.y.trace_eq hd hb hc ha)
    (r.z.trace_eq hd hc ha hb) (by intro e; apply hab; linarith) (by intro e; apply hbc; linarith)
  apply hac
  linarith

end Heat.Normal
