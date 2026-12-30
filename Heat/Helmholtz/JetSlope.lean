module

public import Heat.Helmholtz.JetComplex

@[expose] public section

/-! A simple algebraic root loses no contact order. At a critical root, evaluation gains one order. -/

noncomputable section
namespace Heat.Helmholtz.ScalarJet
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs atPoint diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line


open Conic Polynomial
open scoped Polynomial

variable {p : Point} {n m : ℕ} {z w : GA p} {F G : Polynomial (GA p)}

lemma c_product (hz : z ∈ cvanish p n) (hw : w ∈ cvanish p m) :
    z*w ∈ cvanish p (n+m+1) := by
  obtain ⟨hr,hi⟩ := c_parts.mp hz
  obtain ⟨hs,hj⟩ := c_parts.mp hw
  rw [c_parts,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,zero_mul,zero_mul,add_zero,mul_assoc]
  exact ⟨(vanish p _).add_mem (product_order hr hs)
    ((vanish p _).mul_mem_left _ (product_order hi hj)),
    (vanish p _).add_mem (product_order hr hj) (product_order hi hs)⟩

lemma c_lower (h : z ∈ cvanish p n) (hm : m ≤ n) : z ∈ cvanish p m :=
  ⟨restrict (c_parts.mp h).1 hm,restrict (c_parts.mp h).2 hm⟩

lemma c_eval (F : Polynomial (GA p)) (h : z-w ∈ cvanish p n) :
    F.eval z - F.eval w ∈ cvanish p n := by
  obtain ⟨v,hv⟩ := Polynomial.sub_dvd_eval_sub z w F
  rw [hv]
  exact (cvanish p n).mul_mem_right _ h

lemma slope (F : Polynomial (GA p)) (z : GA p) :
    ∃ Q : Polynomial (GA p), (∀ w, F.eval w - F.eval z = Q.eval w * (w-z)) ∧
      Q.eval z = F.derivative.eval z := by
  have hd : Polynomial.X - C z ∣ F - C (F.eval z) := by
    rw [dvd_iff_isRoot,IsRoot.def,eval_sub,eval_C,sub_self]
  obtain ⟨Q,hQ⟩ := hd
  refine ⟨Q,fun w => ?_,?_⟩
  · simpa only [eval_sub,eval_mul,eval_X,eval_C,mul_comm] using congrArg (eval w) hQ
  have he := congrArg (eval z) (congrArg derivative hQ)
  simpa only [map_sub,derivative_C,sub_zero,derivative_mul,derivative_X,eval_add,eval_sub,
    eval_mul,eval_one,eval_X,eval_C,sub_self,zero_mul,add_zero,one_mul] using he.symm

lemma implicit (F : Polynomial (GA p)) (he : read p w = read p z)
    (hd : read p (F.derivative.eval z) ≠ 0)
    (h : F.eval w - F.eval z ∈ cvanish p n) : w-z ∈ cvanish p n := by
  obtain ⟨Q,hQ,hh⟩ := slope F z
  rw [hQ] at h
  apply c_divide _ h
  have hr : read p (Q.eval w) = read p (Q.eval z) := by
    rw [← eval_map_apply,← eval_map_apply,he]
  rwa [hr,hh]

lemma critical (F : Polynomial (GA p)) (hd : read p (F.derivative.eval z) = 0)
    (h : w-z ∈ cvanish p n) : F.eval w - F.eval z ∈ cvanish p (n+1) := by
  obtain ⟨Q,hQ,hh⟩ := slope F z
  have he : read p w = read p z := by
    have ht := c_lower h (Nat.zero_le n)
    exact Complex.ext (sub_eq_zero.mp (by simpa only [read_re,←map_sub,
      ←QuadraticAlgebra.re_sub] using eval_zero (c_parts.mp ht).1))
      (sub_eq_zero.mp (by simpa only [read_im,←map_sub,
        ←QuadraticAlgebra.im_sub] using eval_zero (c_parts.mp ht).2))
  have hr : read p (Q.eval w) = read p (Q.eval z) := by
    rw [← eval_map_apply,← eval_map_apply,he]
  rw [hQ,mul_comm]
  exact c_product h (c_zero (by rwa [hr,hh]))

end Heat.Helmholtz.ScalarJet
