module

public import Heat.Helmholtz.RealizeLift

@[expose] public section

/-! Analytic solutions of the rational coordinate equations. A solution at a fixed state is unique by repeated differentiation. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace Realize
open Finset

open Null (germs)
open Line (evaluate)
variable {Ω I J : Type*} {p : Ω → Point} {o : Point} {s : I → Batch p}
  {f g : Batch p} {i : Fin 3}

variable {K : Type} {L : SystemN K} {u : K → Batch p}

variable {y : K → ℝ} {t t' : K → germs o}

structure Solution (L : SystemN K) (o : Point) (y : K → ℝ) (t : K → germs o) : Prop where
  value : ∀ j, evaluate o (t j) = y j
  den : ∀ i j, IsUnit (applyAt t (L.den i j))
  grad : ∀ i j, applyAt t (L.den i j) * Line.grad (t j) i = applyAt t (L.num i j)

lemma Solution.unique (h : Solution L o y t) (h' : Solution L o y t') : t' = t := by
  have he (n : ℕ) (j : K) : t' j-t j ∈ Recovery.jet (Line.vanish o 0) n := by
    induction n generalizing j with
    | zero => rw [Recovery.at_zero,Line.zero_jet,map_sub,h'.value,h.value,sub_self]
    | succ n ih =>
      apply Recovery.raise (ih j)
      intro i
      let K := Recovery.jet (Line.vanish o 0) n
      have hh : Recovery.modI K ∘ t' = Recovery.modI K ∘ t := by
        funext k
        rw [Function.comp_apply,Function.comp_apply,←sub_eq_zero,←map_sub]
        exact Recovery.zero_of_mem (ih k)
      have ht := congrArg (Recovery.modI K) (h'.grad i j)
      rw [map_mul,map_applyAt,map_applyAt,hh,←map_applyAt,←map_applyAt,←h.grad,map_mul] at ht
      rw [Line.grad_sub,Pi.sub_apply]
      apply Recovery.mem_of_zero
      rw [map_sub,sub_eq_zero]
      exact ((h.den i j).map (Recovery.modI K)).mul_left_cancel ht
  funext j
  apply sub_eq_zero.mp
  exact Line.separated _ (fun n => by rw [←Recovery.jet_point];exact he n j)

end Realize

end Heat.Helmholtz.Rational
