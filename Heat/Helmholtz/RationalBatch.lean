module

public import Heat.Helmholtz.RationalNoetherian

@[expose] public section

/-! Families of pointed analytic germs. All formulas are to work simultaneously on every member. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

open Null (germs)
open Recovery (Model Law System Cube Harmonic)

variable {Ω I : Type*} {p : Ω → Point}

abbrev Batch (p : Ω → Point) := ∀ x, germs (p x)

def readAt (p : Ω → Point) (x : Ω) : Batch p →+* ℝ :=
  (Line.evaluate (p x)).comp (Pi.evalRingHom (fun x => germs (p x)) x)

def d (i : Fin 3) (f : Batch p) : Batch p := fun x => Line.grad (f x) i

def lap (f : Batch p) : Batch p := fun x => Line.lap (f x)

def const (p : Ω → Point) (μ : Ω → ℝ) : Batch p := fun x => Null.const (p x) (μ x)

def vector (f : Batch p) : Fin 3 → Batch p := fun i => d i f

def gram (f g : Batch p) : Batch p := vector f ⬝ᵥ vector g

lemma lap_sum (f : Batch p) : lap f = ∑ i, d i (d i f) := by
  funext x
  rw [Finset.sum_apply]
  exact Recovery.trace_sum (f x)

lemma gram_value (f g : Batch p) (x : Ω) :
    gram f g x = Line.grad (f x) ⬝ᵥ Line.grad (g x) := by
  simp only [gram,vector,d,dotProduct,Finset.sum_apply,Pi.mul_apply]

lemma d_add (i : Fin 3) (f g : Batch p) : d i (f+g) = d i f + d i g :=
  funext fun _ => Null.diff_add _ _ _

lemma d_mul (i : Fin 3) (f g : Batch p) : d i (f*g) = d i f * g + f * d i g := by
  funext x
  simp only [d,Line.grad,Pi.mul_apply,Pi.add_apply,Null.diff_mul]

lemma d_const (p : Ω → Point) (μ : Ω → ℝ) (i : Fin 3) : d i (const p μ) = 0 :=
  funext fun _ => Null.diff_const _ _

lemma d_neg (i : Fin 3) (f : Batch p) : d i (-f) = -d i f :=
  funext fun _ => Null.diff_neg _ _

lemma d_sub (i : Fin 3) (f g : Batch p) : d i (f-g) = d i f - d i g :=
  funext fun _ => Null.diff_sub _ _ _

lemma d_comm (i j : Fin 3) (f : Batch p) : d i (d j f) = d j (d i f) :=
  funext fun _ => Null.comm _ _ _

lemma d_sum {K : Type*} [Fintype K] (i : Fin 3) (F : K → Batch p) :
    d i (∑ k, F k) = ∑ k, d i (F k) := by
  funext x
  rw [d,Finset.sum_apply,Finset.sum_apply,Recovery.grad_sum]
  rfl

lemma lap_d (i : Fin 3) (f : Batch p) : lap (d i f) = d i (lap f) :=
  funext fun _ => Line.lap_diff _ _

lemma lap_mul (f g : Batch p) : lap (f*g) = lap f*g+f*lap g+2*gram f g := by
  rw [lap_sum,lap_sum,lap_sum,Finset.sum_mul,Finset.mul_sum,gram,dotProduct,Finset.mul_sum,
    ←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [vector,d_mul,d_add]
  ring

end Heat.Helmholtz.Rational
