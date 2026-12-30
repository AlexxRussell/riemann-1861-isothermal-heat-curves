module

public import Heat.Helmholtz.InverseFailure

@[expose] public section

/-! Every exceptional point is simple. The reduced row system is either everywhere regular or supported on two sites at most. -/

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


lemma derivative_third (h : Exceptional a G z) (hs : Valid s) :
    (third a G (star (pole a z))).derivative.eval z ≠ 0 := by
  have hn := h.first hs
  have hw := pole_null a z
  have he : (tilt a (response s (star (pole a z)))).eval z = 0 := by
    rw [tilt_eval,response_symm]
    exact h.balanced hs
  have hd := tilt_simple he (response_axis s _) hn (response_ne s (star_iso hw))
  rw [third_eq s,derivative_mul,eval_add,eval_mul,he,mul_zero,zero_add,eval_mul,
    eval_mul,eval_neg,eval_pow,eval_pow,tilt_eval,tilt_eval]
  exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ hn))
    (pow_ne_zero _ (star_pair hw))) hd

lemma unit_first (s : Sheet G) (a z : ℂ) :
    let R := reciprocal a (Conic.roots G)
    (minor (R 0) (R 1) (unit 0)).eval z =
      (axisC G ⬝ᵥ pole a z)^2 * J (pole a z) 1 s.l := by
  simp [minor_formula,eval_row,s.graph.symbol,unit,atom,graphRow,leib,nextC,jets,vectorJets,
    alongC_zero,axisC]
  ring

lemma unit_second (s : Sheet G) (a z : ℂ) :
    let R := reciprocal a (Conic.roots G)
    (minor (R 0) (R 1) (unit 1)).eval z =
      -(axisC G ⬝ᵥ pole a z)^2 * J (pole a z) 1 s.m := by
  simp [minor_formula,eval_row,s.graph.symbol,unit,atom,graphRow,leib,nextC,jets,vectorJets,
    alongC_zero,axisC]
  ring

lemma Exceptional.site (h : Exceptional a G z) (hs : Valid s) :
    ∃ i, Site (atlas a G) z i := by
  have hh : ∃ M ∈ minors (atlas a G), M.derivative.eval z ≠ 0 :=
    ⟨_,third_mem a (star_iso (pole_null _ _)) h.fails.conjugate,derivative_third h hs⟩
  rcases s.visible (pole_null a z) with hl|hr
  · refine ⟨1,hh,_,atlas_base a G 0 (by decide),_,atlas_base a G 1 (by decide),?_⟩
    rw [unit_second s]
    exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ (h.first hs))) hl
  refine ⟨0,hh,_,atlas_base a G 0 (by decide),_,atlas_base a G 1 (by decide),?_⟩
  rw [unit_first s]
  exact mul_ne_zero (pow_ne_zero _ (h.first hs)) hr

lemma other_site {S : Set Row} {i : Fin 3} (h : Site S z i) :
    ∃ w, z ≠ w ∧ Site S w i := by
  obtain ⟨M,hm,hd⟩ := h.simple
  obtain ⟨U,hu,V,hv,he⟩ := h.independent
  have hn : M.derivative ≠ 0 := fun hz => hd (by rw [hz,Polynomial.eval_zero])
  have hk : minor U V (unit i) ≠ 0 := fun hz => he (by rw [hz,Polynomial.eval_zero])
  have hp : ∀ᶠ w in cofinite, w ≠ z := eventually_cofinite_ne z
  obtain ⟨w,hw,hq,hr⟩ := (hp.and ((eventually_eval_ne_zero_cofinite hn).and
    (eventually_eval_ne_zero_cofinite hk))).exists
  exact ⟨w,hw.symm,⟨M,hm,hq⟩,U,hu,V,hv,hr⟩

theorem Valid.sites (hs : Valid s) (a : ℂ) :
    (∀ z, Regular (atlas a G) z) ∨ ∃ z w i j, Pair (atlas a G) z w i j := by
  by_cases he : ∀ z, Regular (atlas a G) z
  · exact Or.inl he
  obtain ⟨z,hz⟩ : ∃ z, Exceptional a G z := not_forall.mp he
  obtain ⟨i,hi⟩ := hz.site hs
  right
  by_cases hw : ∃ w, w ≠ z ∧ Exceptional a G w
  · obtain ⟨w,hw,hh⟩ := hw
    obtain ⟨j,hj⟩ := hh.site hs
    refine ⟨z,w,i,j,hw.symm,hi,hj,?_⟩
    intro y hy hn
    by_contra hf
    exact hn (hz.two hs hf hh hy hw)
  obtain ⟨w,hn,hj⟩ := other_site hi
  refine ⟨z,w,i,i,hn,hi,hj,?_⟩
  intro y hy _
  by_contra hf
  exact hw ⟨y,hy,hf⟩

end Heat.Helmholtz.Invertible
