module

public import Heat.Helmholtz.RootsAtlas
public import Mathlib.Algebra.QuadraticAlgebra.Basic

@[expose] public section

/-! Complexification of real analytic germs with the usual point evaluation and conjugation. -/

noncomputable section
namespace Heat.Helmholtz.Elliptic
open Flows Real Matrix Set Filter
open scoped Topology ContDiff ComplexConjugate

open Null (germs diff)
open Line (evaluate)

abbrev Q (p : Point) := QuadraticAlgebra (germs p) (-1) 0
abbrev V (p : Point) := Fin 3 → Q p

variable {p : Point} {f g : Q p} {a b : germs p}

def emb (p : Point) : germs p →+* Q p := algebraMap _ _
def imag (p : Point) : Q p := ⟨0,1⟩

lemma emb_re (a : germs p) : (emb p a).re = a := rfl
lemma emb_im (a : germs p) : (emb p a).im = 0 := rfl
lemma emb_inj : Function.Injective (emb p) := QuadraticAlgebra.algebraMap_injective

lemma eq (hr : f.re = g.re) (hi : f.im = g.im) : f = g := QuadraticAlgebra.ext hr hi

lemma real_mul (f g : Q p) : (f*g).re = f.re*g.re - f.im*g.im := by
  rw [QuadraticAlgebra.re_mul]
  ring

lemma imag_mul (f g : Q p) : (f*g).im = f.re*g.im + f.im*g.re := by
  rw [QuadraticAlgebra.im_mul]
  ring

def ev (p : Point) : Q p →+* ℂ where
  toFun f := ⟨evaluate p f.re,evaluate p f.im⟩
  map_zero' := by apply Complex.ext <;> simp
  map_one' := by apply Complex.ext <;> simp [QuadraticAlgebra.re_one,QuadraticAlgebra.im_one]
  map_add' f g := by apply Complex.ext <;> simp
  map_mul' f g := by
    apply Complex.ext <;> simp only [Complex.mul_re,Complex.mul_im,real_mul,imag_mul,
      map_sub,map_add,map_mul]

lemma ev_re (f : Q p) : (ev p f).re = evaluate p f.re := rfl
lemma ev_im (f : Q p) : (ev p f).im = evaluate p f.im := rfl
lemma ev_emb (a : germs p) : ev p (emb p a) = ↑(evaluate p a) := by
  apply Complex.ext <;> simp [ev_re,ev_im,emb_re,emb_im]

lemma ev_imag (p : Point) : ev p (imag p) = Complex.I := by
  apply Complex.ext <;> simp [ev_re,ev_im,imag]

lemma imag_sq (p : Point) : imag p ^ 2 = -1 := by
  apply eq <;> simp only [sq,real_mul,imag_mul,imag,QuadraticAlgebra.re_neg,
    QuadraticAlgebra.im_neg,QuadraticAlgebra.re_one,QuadraticAlgebra.im_one] <;> ring

lemma express (f : Q p) : emb p f.re + imag p*emb p f.im = f := by
  apply eq <;> simp only [QuadraticAlgebra.re_add,QuadraticAlgebra.im_add,
    real_mul,imag_mul,emb_re,emb_im,imag] <;> ring

lemma ev_star (f : Q p) : ev p (star f) = conj (ev p f) := by
  apply Complex.ext <;> simp [ev_re,ev_im,QuadraticAlgebra.re_star,QuadraticAlgebra.im_star]

lemma norm (f : Q p) : QuadraticAlgebra.norm f = f.re^2+f.im^2 := by
  rw [QuadraticAlgebra.norm_def]
  ring

lemma unit (hf : ev p f ≠ 0) : IsUnit f := by
  apply QuadraticAlgebra.isUnit_iff_norm_isUnit.mpr
  apply Recovery.unit
  have hh := congrArg (ev p) (QuadraticAlgebra.algebraMap_norm_eq_mul_star f)
  change ev p (emb p _) = _ at hh
  rw [ev_emb,map_mul,ev_star] at hh
  apply Complex.ofReal_ne_zero.mp
  rw [hh]
  exact mul_ne_zero hf (by simpa using hf)

lemma two (p : Point) : IsUnit (2 : Q p) := unit (by rw [map_ofNat]; norm_num)

end Heat.Helmholtz.Elliptic
