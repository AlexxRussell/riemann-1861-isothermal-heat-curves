module

public import Heat.Helmholtz.RationalVector

@[expose] public section

/-! The characteristic root is read in the scaled complex coordinates without choosing a sign. -/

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

structure Branches (X : Collection p) (Z : ComplexBatch p) : Prop where
  resonant : ∀ x, Elliptic.Resonant (X.model x) (Z x)
  defect : RegularQ (fun x => Elliptic.defect (X.model x) (Z x))

lemma Branches.unit (h : Branches X Z) : Good (readAt p) (im Z) :=
  fun x => (h.resonant x).nonreal (X.system x)

lemma Branches.value (h : Branches X Z) : re Z = -X.V 0 0 ∧
    im Z*im Z = X.U 0 0-X.V 0 0*X.V 0 0 := by
  have h₀ (x : Ω) := (h.resonant x).root
  have h₁ (x : Ω) : (Z x).re = -((X.model x).V 0 0) := by
    have he := congrArg QuadraticAlgebra.im (h₀ x)
    simp only [sq,two_mul,QuadraticAlgebra.im_add,Elliptic.row,Elliptic.imag_mul,
      QuadraticAlgebra.re_add,Elliptic.emb_re,Elliptic.emb_im,QuadraticAlgebra.im_zero] at he
    apply (Recovery.unit (u:=(Z x).im) (h.unit x)).mul_left_cancel
    have hh : IsUnit (2 : germs (p x)) := Recovery.unit (by rw [map_ofNat];norm_num)
    apply hh.mul_left_cancel
    linear_combination he
  refine ⟨funext h₁,?_⟩
  funext x
  have he := congrArg QuadraticAlgebra.re (h₀ x)
  simp only [sq,two_mul,QuadraticAlgebra.re_add,Elliptic.row,Elliptic.real_mul,
    QuadraticAlgebra.im_add,Elliptic.emb_re,Elliptic.emb_im,QuadraticAlgebra.re_zero,h₁] at he
  change (Z x).im*(Z x).im = (X.model x).U 0 0 - (X.model x).V 0 0*(X.model x).V 0 0
  linear_combination -he

lemma Branches.scale (h : Branches X Z) (r : Visible s 3 X) : Scale s 2 (im Z) := by
  refine ⟨h.unit,?_⟩
  rw [h.value.2]
  have hv := X.chartV.jet r.left r.right r.V 0 0 (by decide)
  exact (X.chartU.jet r.left r.right r.U 0 0 (by decide)).sub (hv.mul hv)

lemma Branches.root (h : Branches X Z) (r : Visible s 3 X) : Clear s 2 (im Z) Z := by
  refine ⟨?_,(h.scale r).square⟩
  rw [h.value.1,←zero_sub]
  exact Jet.zero.sub (X.chartV.jet r.left r.right r.V 0 0 (by decide))

end Heat.Helmholtz.Rational
