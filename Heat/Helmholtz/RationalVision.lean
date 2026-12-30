module

public import Heat.Helmholtz.RationalDagger

@[expose] public section

/-! Read the leading term of a complex contraction with real unknowns, retaining real polynomial coefficients. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

open Null (germs)
open Recovery (Model Law System Cube Harmonic)

variable {Ω I : Type*} {p : Ω → Point}

variable {s : I → Batch p} {a b c f g h : Batch p} {n k : ℕ} {i j : Fin 3}

open Elliptic (Q emb G ev)

variable {w : Batch p} {F G' T : ComplexBatch p} {X : Collection p}

variable {L M : ∀ x, Elliptic.V (p x)} {Z : ComplexBatch p}

variable {x : Ω} {v : ThirdIndex → ℝ} {y z : ℂ}

structure Vision (s : I → Batch p) (X : Collection p) (x : Ω) (v : ThirdIndex → ℝ)
    (i : Fin 3) (w : Batch p) (F : ComplexBatch p) (y : ℂ) : Prop where
  real : Shadow s X x v i (re F) y.re
  imag : Shadow s X x v i (w*im F) (readAt p x w*y.im)

lemma Vision.zero : Vision s X x v i w 0 0 := by
  have ht : Clear s 1 w 0 := Clear.zero
  exact ⟨ht.real.shadow,by rw [Complex.zero_im,mul_zero];exact ht.imag.shadow⟩

lemma Vision.add (hf : Vision s X x v i w F y) (hg : Vision s X x v i w G' z) :
    Vision s X x v i w (F+G') (y+z) := by
  refine ⟨hf.real.add hg.real,?_⟩
  rw [show im (F+G') = im F + im G' from rfl,mul_add,Complex.add_im,mul_add]
  exact hf.imag.add hg.imag

lemma Vision.sum {K : Type*} [Fintype K] {u : K → ComplexBatch p} {t : K → ℂ}
    (hf : ∀ j, Vision s X x v i w (u j) (t j)) :
    Vision s X x v i w (∑ j,u j) (∑ j,t j) := by
  classical
  generalize (Finset.univ : Finset K) = S
  induction S using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.sum_empty];exact Vision.zero
  | @insert j S hj ih =>
    rw [Finset.sum_insert hj,Finset.sum_insert hj];exact (hf j).add ih

lemma Vision.kill (hf : Vision s X x v i w F y)
    (hv : Probe (readAt p) s (third X) x v) (hw : Good (readAt p) w)
    (he : Clear s 1 w F) : y = 0 := by
  apply Complex.ext
  · exact hv.kill (he.real.lower i).base hf.real.top
  exact (mul_eq_zero.mp (hv.kill (he.imag.lower i).base hf.imag.top)).resolve_left (hw x)

lemma Shadow.complex {r : ℝ} (hf : Shadow s X x v i f r) (hg : Clear s 1 w G') :
    Vision s X x v i w (G'*embB f) (ev (p x) (G' x)*↑r) := by
  constructor
  · rw [re_mul,show im (embB f) = 0 from rfl,mul_zero,sub_zero,
      Complex.mul_re,Complex.ofReal_im,mul_zero,sub_zero]
    exact hf.left hg.real
  rw [im_mul,show im (embB f) = 0 from rfl,mul_zero,zero_add,
    Complex.mul_im,Complex.ofReal_im,mul_zero,zero_add,←mul_assoc,←mul_assoc]
  have ht := hf.left hg.imag
  rw [map_mul] at ht
  exact ht

end Heat.Helmholtz.Rational
