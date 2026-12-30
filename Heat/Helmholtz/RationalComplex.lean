module

public import Heat.Helmholtz.RationalScale

@[expose] public section

/-! Complex arithmetic over real state coordinates. Multiplication and division use the positive square of the imaginary factor. -/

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

lemma re_mul (F G' : ComplexBatch p) : re (F*G') = re F*re G' - im F*im G' :=
  funext fun _ => Elliptic.real_mul _ _

lemma im_mul (F G' : ComplexBatch p) : im (F*G') = re F*im G' + im F*re G' :=
  funext fun _ => Elliptic.imag_mul _ _

lemma Scale.pair (hw : Scale s n w) (hf : Clear s n w F) (hg : Clear s n w G') :
    Jet s n (im F*im G') := by
  apply hw.square.cancel (hw.unit.mul hw.unit)
  rw [mul_mul_mul_comm]
  exact hf.imag.mul hg.imag

lemma Clear.mul (hf : Clear s n w F) (hg : Clear s n w G') (hw : Scale s n w) :
    Clear s n w (F*G') := by
  constructor
  · rw [re_mul]
    exact (hf.real.mul hg.real).sub (hw.pair hf hg)
  rw [im_mul]
  convert (hf.real.mul hg.imag).add (hf.imag.mul hg.real) using 1
  ring

def RegularQ (F : ComplexBatch p) := ∀ x, ev (p x) (F x) ≠ 0

lemma RegularQ.norm (hr : RegularQ F) :
    Good (readAt p) (re F*re F + im F*im F) := by
  intro x he
  rw [map_add,map_mul,map_mul] at he
  apply hr x
  apply Complex.ext
  · change readAt p x (re F) = 0
    nlinarith [sq_nonneg (readAt p x (im F))]
  change readAt p x (im F) = 0
  nlinarith [sq_nonneg (readAt p x (re F))]

lemma Clear.cancel (hf : Clear s n w F) (hw : Scale s n w) (hr : RegularQ F)
    (hg : Clear s n w (F*G')) : Clear s n w G' := by
  have ht := (hf.real.mul hf.real).add (hw.pair hf hf)
  constructor
  · apply ht.cancel hr.norm
    convert (hf.real.mul hg.real).add (hw.pair hf hg) using 1
    rw [re_mul,im_mul]
    ring
  apply ht.cancel hr.norm
  convert (hf.real.mul hg.imag).sub (hf.imag.mul hg.real) using 1
  rw [re_mul,im_mul]
  ring

end Heat.Helmholtz.Rational
