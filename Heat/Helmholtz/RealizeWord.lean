module

public import Heat.Helmholtz.RealizeTaylor

@[expose] public section

/-! Identify words of the derivations on the germ ring with mixed Fréchet derivatives in the standard frame. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace Realize
open Finset

variable {m n k : ℕ} {C B D M : ℝ}

variable {A I : Type*} [CommRing A] {s : I → A} {a b : A}

variable {E : Space A}

open Null (germs atPoint)
open Line (evaluate grad)
variable {o : Point} {F : Scalar} {f g : germs o}

def ringAt (o : Point) : Space (germs o) where
  χ := evaluate o
  D := fun i => {
    toFun := fun f => Line.grad f i
    map_zero' := Line.diff_zero _
    map_add' := fun a b => Null.diff_add _ a b }
  mul := fun i a b => Null.diff_mul (axis i) a b
  commute := fun i j f => Null.comm (axis i) (axis j) f

lemma Space.outer (E : Space A) (i : Fin 3) (w : List (Fin 3)) (a : A) :
    E.word (i::w) a = E.D i (E.word w a) := by
  induction w generalizing a with
  | nil => rfl
  | cons j w ih =>
    change E.word w (E.D j (E.D i a)) = E.D i (E.word w (E.D j a))
    rw [E.commute j i]
    exact ih (E.D j a)

def steps : List (Fin 3) → Scalar → Scalar
  | [], F => F
  | i::w, F => Heat.Helmholtz.D (axis i) (steps w F)

lemma steps_analytic (hf : AnalyticAt ℝ F o) (w : List (Fin 3)) :
    AnalyticAt ℝ (steps w F) o := by
  induction w with
  | nil => exact hf
  | cons i w ih => exact anaD ih _

lemma germ_word (hf : AnalyticAt ℝ F o) (w : List (Fin 3)) :
    (ringAt o).word w (Null.atPoint hf) = Null.atPoint (steps_analytic hf w) := by
  induction w with
  | nil => rfl
  | cons i w ih => rw [Space.outer,ih];rfl

lemma steps_axis (hf : AnalyticAt ℝ F o) (t : Word n) :
    steps (List.ofFn t) F o = iteratedFDeriv ℝ n F o (axis ∘ t) := by
  induction n generalizing o with
  | zero => rw [List.ofFn_zero,steps,iteratedFDeriv_zero_apply]
  | succ n ih =>
    have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ n F) o :=
      (hf.contDiffAt (n:=ω)).differentiableAt_iteratedFDeriv (by simp)
    have hh : steps (List.ofFn (Fin.tail t)) F =ᶠ[𝓝 o]
        (fun y => iteratedFDeriv ℝ n F y (Fin.tail (axis ∘ t))) :=
      hf.eventually_analyticAt.mono (fun _ hy => ih hy (Fin.tail t))
    rw [List.ofFn_succ,steps,Heat.Helmholtz.D,hd.iteratedFDeriv_succ_apply_left',←hh.fderiv_eq]
    rfl

end Realize

end Heat.Helmholtz.Rational
