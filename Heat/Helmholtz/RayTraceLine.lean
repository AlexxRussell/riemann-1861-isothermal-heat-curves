module

public import Heat.Helmholtz.RaySlice

@[expose] public section

/-! Restriction commutes with the axial derivative and kills both transverse derivatives. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace Ray
open Null (germs)
open Line (evaluate vanish)
variable {Ω I J : Type*} [Fintype J] {p : Ω → Point} {s : I → Batch p} {u : J → Batch p}
  {x : Ω} {v : J → ℝ} {f g : Batch p} {F G : germs (p x)} {n m : ℕ}

open Heat.Helmholtz.Rational.Cauchy (First Law Along Admissible axial)
open Realize (Invariant gen Transfer Send)
variable {l : Fin 3} {K : Type} {a : K → Batch p} {c : Bool → Batch p}

open Null (atPoint)
open ODEBasis (Derivative derivatives)
variable {o : Point}


def Univariate (l : Fin 3) (f : germs 0) := ∀ i, i ≠ l → Line.grad f i = 0

lemma restrict_deriv (l i : Fin 3) (f : germs o) :
    Line.grad (restriction o l f) i =
      if i = l then restriction o l (Line.grad f l) else 0 := by
  obtain ⟨F,hF,rfl⟩ := Null.rep f
  have h : AnalyticAt ℝ F (lineAt o l 0) := by rwa [line_zero]
  have hc := h.comp (line_analytic o l 0)
  have ht : ∀ᶠ z in 𝓝 (0 : Point), D (axis i) (F ∘ lineAt o l) z =
      fderiv ℝ F (lineAt o l z) ((axis i l) • axis l) := by
    filter_upwards [(line_tendsto o l).eventually hF.eventually_analyticAt] with z hz
    rw [D,fderiv_comp z hz.differentiableAt (line_analytic o l z).differentiableAt,
      ContinuousLinearMap.comp_apply,←line_slope]
    rfl
  split
  · subst i
    exact (Null.eq_iff (anaD hc (axis l)) ((anaD h (axis l)).comp (line_analytic o l 0))).mpr
      (ht.mono fun z hz => by simpa [axis,Pi.single_apply,D] using hz)
  rename_i hi
  exact (Null.zero_iff (anaD hc (axis i))).mpr
    (ht.mono fun z hz => by simpa [axis,Pi.single_apply,hi,Ne.symm hi] using hz)

lemma restrict_axis (l : Fin 3) (f : germs o) :
    Line.grad (restriction o l f) l = restriction o l (Line.grad f l) := by
  rw [restrict_deriv,ite_eq_left rfl]

lemma restrict_univariate (l : Fin 3) (f : germs o) : Univariate l (restriction o l f) :=
  fun i hi => by rw [restrict_deriv,ite_eq_right hi]

def ordinary (o : Point) (l : Fin 3) : Derivative (germs o) :=
  ⟨(Realize.ringAt o).D l,(Realize.ringAt o).mul l⟩

lemma shifted (l : Fin 3) (f : germs o) (n : ℕ) :
    (ordinary o l).act^[n] f = (Realize.ringAt o).word (List.replicate n l) f := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',List.replicate_succ,Realize.Space.outer,ih];rfl

end Ray

end Heat.Helmholtz.Rational
