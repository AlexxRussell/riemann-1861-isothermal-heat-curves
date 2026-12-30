module

public import Heat.Flows.AxisSystem
public import Heat.Flows.Projection

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Quadratic.Axis

/-! Explicit coordinate equations. An arbitrary constant term can
be removed by a translation of the label. -/

def table (a b c d e f : ℝ) : Mat := !![a,b,c;b,e,d;c,d,f]

def poly (a b c d e f u v w : ℝ) (p : Point) : ℝ :=
  a*p 0^2+2*b*p 0*p 1+2*c*p 0*p 2+2*d*p 1*p 2+e*p 1^2+f*p 2^2+
    2*u*p 0+2*v*p 1+2*w*p 2

def form (a b c d e f u v w : ℝ) : Form :=
  ⟨table a b c d e f, ![u,v,w],0,by ext i j; fin_cases i <;> fin_cases j <;> rfl⟩

variable {a b c d e f k m n u v w : ℝ}

lemma table_mul (a b c d e f : ℝ) (p : Point) :
    table a b c d e f *ᵥ p =
      ![a*p 0+b*p 1+c*p 2,b*p 0+e*p 1+d*p 2,c*p 0+d*p 1+f*p 2] := by
  apply three_coords <;> simp only [table,mulVec,dot₃,Matrix.of_apply,Matrix.cons_val]

lemma form_poly (a b c d e f u v w : ℝ) :
    (form a b c d e f u v w).value = poly a b c d e f u v w := by
  funext p
  simp only [Form.value,form,table_mul,dot₃,Matrix.cons_val,poly]
  ring

lemma poly_smooth : ContDiff ℝ 2 (poly a b c d e f u v w) := by
  rw [← form_poly]
  exact Form.smooth _

def X (k m n : ℝ) (p : Point) := p 0^2+k*p 1^2+2*m*p 1+2*n*p 2
abbrev Y (b c d e f u v w : ℝ) := poly 0 b c d e f u v w

lemma x_form (k m n : ℝ) :
    (form 1 0 0 0 k 0 0 m n).value = X k m n := by
  rw [form_poly]
  funext p
  simp [poly,X]

lemma x_smooth : ContDiff ℝ 2 (X k m n) := by
  rw [← x_form]
  exact Form.smooth _

def PairTest (k m n b c d e f u v w : ℝ) :=
  Test (X k m n) (Y b c d e f u v w)

lemma PairTest.system (h : PairTest k m n b c d e f u v w) :
    System k b c d e f 0 m n u v w := by
  unfold PairTest Y at h
  rw [← x_form,← form_poly] at h
  have hh := Form.law h
  have hm : table 1 0 0 0 k 0 = M k := rfl
  have hn : table 0 b c d e f = N b c d e f := rfl
  simp only [form,hm,hn] at hh
  exact system_of_law hh

lemma PairTest.common (h : PairTest k m n b c d e f u v w) (z : Point)
    (h₁ : M k *ᵥ z = 0) (h₂ : N b c d e f *ᵥ z = 0)
    (h₃ : ![0,m,n] ⬝ᵥ z = 0) (h₄ : ![u,v,w] ⬝ᵥ z = 0) : z = 0 := by
  unfold PairTest Y at h
  rw [← x_form,← form_poly] at h
  exact Form.no_common _ _ h h₁ h₂ h₃ h₄

lemma PairTest.uses_last (h : PairTest k m 0 b 0 0 e 0 u v w) : w ≠ 0 := by
  intro he
  have h₀ := h.common ![0,0,1] (by simp [M_mul]) (by simp [N_mul])
    (by simp) (by simp [he])
  norm_num at h₀

end Quadratic.Axis
end Heat.Flows
