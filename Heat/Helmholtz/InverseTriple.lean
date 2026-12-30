module

public import Heat.Helmholtz.InverseTilt

@[expose] public section

/-! Factor the minor of the first two cofactor rows and an additional selected-root row. -/

noncomputable section
namespace Heat.Helmholtz.Invertible
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs atPoint diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line hiding read

open ScalarJet (GA read lift solid cvanish)

open Conic Polynomial
open scoped Polynomial

variable {p : Point} {G : Fin 3 → germs p} {s : Sheet G}
  {a z b : ℂ} {q u v w : Direction}


lemma tilt_power (q : Direction) (a : ℂ) :
    turn a 6 (cut q ^ 3) = tilt a q ^ 3 := by
  rw [pow_succ,pow_succ (tilt _ _),turn_mul a (cut_pow_bound q 2) (cut_bound q),pow_two,
    pow_two,turn_mul a (cut_bound q) (cut_bound q)]
  rfl

lemma extra_turn (G : Fin 3 → germs p) (q : Direction) (a : ℂ) :
    vector a 8 (extra G q) =
    ![C (-J q 1 (G 1)) * (tilt a q ^ 3 * tilt a (axisC G)),
      C (J q 1 (G 0)) * (tilt a q ^ 3 * tilt a (axisC G)),0] := by
  have he : turn a 8 (cut q ^ 3 * cut (axisC G)) = tilt a q ^ 3 * tilt a (axisC G) := by
    rw [turn_mul a (cut_pow_bound q 3) (cut_bound _),tilt_power]
    rfl
  funext i
  fin_cases i <;> simp [vector,extra,←smul_eq_C_mul,he]

def third (a : ℂ) (G : Fin 3 → germs p) (q : Direction) :=
  minor (reciprocal a (Conic.roots G) 0) (reciprocal a (Conic.roots G) 1)
    (vector a 8 (extra G q))

lemma third_mem (a : ℂ) (hq : Isotropic q) (hf : Fails G q) :
    third a G q ∈ minors (atlas a G) :=
  ⟨_,atlas_base a G 0 (by decide),_,atlas_base a G 1 (by decide),_,atlas_extra a hq hf,rfl⟩

lemma third_eval (s : Sheet G) (a z : ℂ) (q : Direction) :
    (third a G q).eval z =
      -(axisC G ⬝ᵥ pole a z)^3 * (q ⬝ᵥ pole a z)^3 * (response s (pole a z) ⬝ᵥ q) := by
  rw [third,extra_turn,minor_formula]
  simp only [eval_add,eval_mul,eval_sub,eval_pow,eval_row,s.graph.symbol,Matrix.cons_val,
    tilt_eval,eval_C,Polynomial.eval_zero,response_dot,graphRow,leib,nextC,jets,vectorJets,
    alongC_zero,axisC]
  ring

lemma third_eq (s : Sheet G) (a : ℂ) (q : Direction) :
    third a G q = -(tilt a (axisC G))^3 * (tilt a q)^3 * tilt a (response s q) := by
  apply Polynomial.funext
  intro z
  rw [third_eval s,eval_mul,eval_mul,eval_neg,eval_pow,eval_pow,tilt_eval,tilt_eval,
    tilt_eval,response_symm]

end Heat.Helmholtz.Invertible
