module

public import Heat.Helmholtz.RayConverge

@[expose] public section

/-! A commuting quasilinear differential ring is analytically realized from factorial bounds on a single line. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace Cauchy
open Realize (Space bound bound_conv bound_pos conv conv_succ conv_zero)
variable {p : Fin 3} {m n k : ℕ} {C D M B T : ℝ}
  {A I : Type*} [CommRing A] {s : I → A} {a b : A} {E : Space A}

open Realize (series Bounded series_bound Spec centered steps_axis Word series_derivative
  Horizontal Generates germ_word)
open Null (germs)
open scoped NNReal ENNReal
variable {o : Point}


def axial (E : Space A) (p : Fin 3) (s : I → A) (j : I × ℕ) :=
  E.word (List.replicate j.2 p) (s j.1)

lemma along_spec (h : ∀ i, ∃ f : germs o, Spec E (s i) f) (p : Fin 3) (j : I × ℕ) :
    ∃ f : germs o, Spec E (axial E p s j) f := by
  rcases j with ⟨i,n⟩
  induction n with
  | zero => exact h i
  | succ n ih =>
    obtain ⟨f,hf⟩ := ih
    refine ⟨Line.grad f p,?_⟩
    rw [axial,List.replicate_succ,E.outer]
    exact hf.diff p

lemma poly_spec (h : ∀ i, ∃ f : germs o, Spec E (s i) f) (q : Poly I) :
    ∃ f : germs o, Spec E (applyAt s q) f := by
  induction q using MvPolynomial.induction_on with
  | C j => rw [applyAt_C];exact ⟨_,Spec.int E o j⟩
  | add P Q ih jh =>
    obtain ⟨f,hf⟩ := ih
    obtain ⟨g,hg⟩ := jh
    rw [map_add]
    exact ⟨_,hf.add hg⟩
  | mul_X P i ih =>
    obtain ⟨f,hf⟩ := ih
    obtain ⟨g,hg⟩ := h i
    rw [map_mul,applyAt_X]
    exact ⟨_,hf.mul hg⟩

theorem Law.realize [Fintype I] (h : Law E p s) (hg : Generates (axial E p s))
    (hM : 1 ≤ M) (hB : 1 ≤ B) (ha : Along E p s M B) (o : Point) :
    ∃! φ : A →+* germs o, Horizontal E o φ := by
  obtain ⟨T,hT,hh⟩ := h.majorize hM hB ha
  have hb (i) := standard (fun n => hh n i) hM hB hT
  have hc (i) := represent (radius (hb i) hM (one_le_mul_of_one_le_of_one_le hB hT)) o
  have hs (a : A) : ∃ f : germs o, Spec E a f := by
    obtain ⟨q,rfl⟩ := hg a
    exact poly_spec (along_spec hc p) q
  choose F hs using hs
  let φ : A →+* germs o := {
    toFun := F
    map_one' := (hs 1).unique (by simpa using Spec.int E o 1)
    map_mul' := fun a b => (hs (a*b)).unique ((hs a).mul (hs b))
    map_zero' := (hs 0).unique (by simpa using Spec.int E o 0)
    map_add' := fun a b => (hs (a+b)).unique ((hs a).add (hs b)) }
  refine ⟨φ,⟨fun a => (hs a).value,fun i a => ((hs a).diff i).unique (hs _)⟩,?_⟩
  intro ψ hψ
  apply RingHom.ext
  intro a
  exact (hψ.spec a).unique (hs a)

end Cauchy

end Heat.Helmholtz.Rational
