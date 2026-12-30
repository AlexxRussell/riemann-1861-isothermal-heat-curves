module

public import Heat.Flows.FieldGerm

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


def atMark (p : Labels) : Poly p →+* P := mapRingHom (evaluate p)

def specialize (t : ℝ) (F : Family) := fun q => (F q).eval t

def regular (F : Family) (p : Labels) := ∃ G, Presented p F G

namespace Presented

lemma mark (h : Presented p F G) : atMark p G = F p := by
  induction h with
  | lift h => simp [atMark]
  | var => simp [atMark]
  | add _ _ hf hg => rw [map_add,hf,hg];rfl
  | mul _ _ hf hg => rw [map_mul,hf,hg];rfl
  | congr _ he ih => exact ih.trans he.self_of_nhds

lemma analytic (h : Presented p F G) (t : ℝ) : AnalyticAt ℝ (specialize t F) p := by
  induction h with
  | lift h => exact h.congr (Eventually.of_forall fun _ => eval_C.symm)
  | var => exact (analyticAt_const (v := t)).congr (Eventually.of_forall fun _ => eval_X.symm)
  | add _ _ hf hg => exact (hf.add hg).congr (Eventually.of_forall fun _ => eval_add.symm)
  | mul _ _ hf hg => exact (hf.mul hg).congr (Eventually.of_forall fun _ => eval_mul.symm)
  | congr _ he ih => exact ih.congr (he.mono fun _ eq => congrArg (eval t) eq)

lemma eval_germ (h : Presented p F G) (t : ℝ) :
    G.eval (scalar p t) = Bivariate.atPoint (h.analytic t) := by
  induction h with
  | lift h =>
    rw [eval_C,Bivariate.eq_iff]
    exact Eventually.of_forall fun _ => eval_C.symm
  | var =>
    rw [eval_X,scalar,Bivariate.eq_iff]
    exact Eventually.of_forall fun _ => eval_X.symm
  | add hf hg hf' hg' =>
    rw [eval_add,hf',hg']
    apply (Bivariate.eq_iff ((hf.analytic t).add (hg.analytic t)) _).mpr
    exact Eventually.of_forall fun _ => eval_add.symm
  | mul hf hg hf' hg' =>
    rw [eval_mul,hf',hg']
    apply (Bivariate.eq_iff ((hf.analytic t).mul (hg.analytic t)) _).mpr
    exact Eventually.of_forall fun _ => eval_mul.symm
  | congr _ he ih =>
    rw [ih,Bivariate.eq_iff]
    exact he.mono fun _ eq => congrArg (eval t) eq

lemma nearby (h : Presented p F G) : ∀ᶠ q in 𝓝 p, regular F q := by
  induction h with
  | lift h => exact h.eventually_analyticAt.mono fun _ hh => ⟨_,.lift hh⟩
  | var => exact Eventually.of_forall fun _ => ⟨_,.var⟩
  | add _ _ hf hg =>
    filter_upwards [hf,hg] with q ⟨_,hu⟩ ⟨_,hv⟩
    exact ⟨_,hu.add hv⟩
  | mul _ _ hf hg =>
    filter_upwards [hf,hg] with q ⟨_,hu⟩ ⟨_,hv⟩
    exact ⟨_,hu.mul hv⟩
  | congr _ he ih =>
    filter_upwards [ih,eventually_eventually_nhds.mpr he] with q ⟨_,hh⟩ he'
    exact ⟨_,hh.congr he'⟩

end Presented

end Field
end Spectral
end Heat.Flows
