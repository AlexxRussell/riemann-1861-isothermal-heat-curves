module

public import Heat.Flows.BivariateHessian
public import Mathlib.Topology.Germ
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.Analysis.Analytic.Order

@[expose] public section

/-! The ideals of germs vanishing through a given jet order.
In the analytic category the intersection of all these ideals is zero. -/

noncomputable section
namespace Heat.Helmholtz.Fiber
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


namespace Order

open Bivariate

variable {p : Labels} {F : Labels → ℝ} {f g : germs p}

def evaluate (p : Labels) : germs p →+* ℝ := Germ.valueRingHom.comp (germs p).subtype

@[simp] lemma evaluate_at (h : AnalyticAt ℝ F p) : evaluate p (atPoint h) = F p := rfl

@[simp] lemma evaluate_scalar (p : Labels) (r : ℝ) : evaluate p (scalar p r) = r := rfl

lemma unit_of_ne (h : evaluate p f ≠ 0) : IsUnit f := by
  obtain ⟨F,hF,rfl⟩ := rep f
  have hn : F p ≠ 0 := h
  let g := atPoint (hF.inv hn)
  refine isUnit_iff_exists_inv.mpr ⟨g,?_⟩
  apply (eq_iff (hF.mul (hF.inv hn)) (show AnalyticAt ℝ (fun _ : Labels => (1:ℝ)) p
    from analyticAt_const)).mpr
  filter_upwards [hF.continuousAt.eventually_ne hn] with z hz
  exact mul_inv_cancel₀ hz

def prolong (I : Ideal (germs p)) : Ideal (germs p) where
  carrier := {f | f ∈ I ∧ X f ∈ I ∧ Y f ∈ I}
  zero_mem' := ⟨I.zero_mem,by simp [X],by simp [Y]⟩
  add_mem' := by
    rintro f g ⟨hf,hx,hy⟩ ⟨hg,hx',hy'⟩
    exact ⟨I.add_mem hf hg,by rw [X,diff_add]; exact I.add_mem hx hx',
      by rw [Y,diff_add]; exact I.add_mem hy hy'⟩
  smul_mem' := by
    rintro c f ⟨hf,hx,hy⟩
    change c*f ∈ I ∧ X (c*f) ∈ I ∧ Y (c*f) ∈ I
    exact ⟨I.mul_mem_left c hf,
      by rw [X,diff_mul]; exact I.add_mem (I.mul_mem_left _ hf) (I.mul_mem_left _ hx),
      by rw [Y,diff_mul]; exact I.add_mem (I.mul_mem_left _ hf) (I.mul_mem_left _ hy)⟩

def vanish (p : Labels) : ℕ → Ideal (germs p)
  | 0 => RingHom.ker (evaluate p)
  | n+1 => prolong (vanish p n)

lemma zero_jet : f ∈ vanish p 0 ↔ evaluate p f = 0 := Iff.rfl

lemma succ_jet {n : ℕ} : f ∈ vanish p (n+1) ↔
    f ∈ vanish p n ∧ X f ∈ vanish p n ∧ Y f ∈ vanish p n := Iff.rfl

lemma diff_expand (v : Labels) (f : germs p) :
    diff v f = scalar p (v 0)*X f + scalar p (v 1)*Y f := by
  obtain ⟨F,hF,rfl⟩ := rep f
  apply Subtype.ext
  apply Germ.coe_eq.mpr
  filter_upwards with z
  change fderiv ℝ F z v = v 0 * fderiv ℝ F z e₁ + v 1 * fderiv ℝ F z e₂
  conv => lhs; rw [labels_decomp v,map_add,map_smul,map_smul]
  rfl

lemma lower {n : ℕ} (h : f ∈ vanish p (n+1)) (v : Labels) :
    diff v f ∈ vanish p n := by
  rw [diff_expand]
  exact (vanish p n).add_mem ((vanish p n).mul_mem_left _ (succ_jet.mp h).2.1)
    ((vanish p n).mul_mem_left _ (succ_jet.mp h).2.2)

end Order

end Heat.Helmholtz.Fiber
