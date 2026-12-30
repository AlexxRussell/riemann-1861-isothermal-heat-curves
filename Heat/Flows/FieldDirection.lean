module

public import Heat.Flows.FieldEvaluation

@[expose] public section

noncomputable section
namespace Heat.Flows
open Filter Set


namespace Spectral
open Polynomial Module


namespace Field
open Bivariate Heat.Helmholtz.Fiber.Order
open scoped Topology
variable {p q v : Labels}

variable {F H : Family} {G J : Poly p} {t : ℝ}


lemma atMark_eval (G : Poly p) (t : ℝ) :
    (atMark p G).eval t = evaluate p (G.eval (scalar p t)) := by
  change (G.map (evaluate p)).eval t = _
  rw [eval_map]
  exact eval₂_at_apply (p := G) (evaluate p) (scalar p t)

lemma eval_D (G : Poly p) (t : ℝ) :
    (D v G).eval (scalar p t) = diff v (G.eval (scalar p t)) := by
  induction G using Polynomial.induction_on' with
  | add a b ha hb => rw [map_add,eval_add,eval_add,diff_add,ha,hb]
  | monomial n a =>
    have hh : diff v (scalar p t ^ n) = 0 := by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ,diff_mul,ih,diff_scalar];ring
    rw [← C_mul_X_pow_eq_monomial,D_mul,Derivation.leibniz_pow,D_X]
    simp [diff_mul,hh]

def dir (v : Labels) (F : Family) (p : Labels) : P := by
  classical
  exact if h : ∃ r : P, ∀ t : ℝ, r.eval t = step v (specialize t F) p
    then h.choose else 0

lemma Presented.dir_eval (h : Presented p F G) (v : Labels) (t : ℝ) :
    (dir v F p).eval t = step v (specialize t F) p := by
  have he : ∃ r : P, ∀ t : ℝ, r.eval t = step v (specialize t F) p := by
    refine ⟨atMark p (D v G),fun s => ?_⟩
    rw [atMark_eval,eval_D,h.eval_germ,value,evaluate_at]
  unfold dir
  rw [dite_eq_left he]
  exact he.choose_spec t

lemma Presented.mark_dir (h : Presented p F G) (v : Labels) :
    atMark p (D v G) = dir v F p := by
  apply Polynomial.funext
  intro t
  rw [h.dir_eval,atMark_eval,eval_D,h.eval_germ,value,evaluate_at]

end Field
end Spectral
end Heat.Flows
