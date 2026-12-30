module

public import Heat.Flows.SplitError

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Split
open Quadratic Thermal Bivariate
open scoped ContDiff

variable {U : Set Labels} {I : Set ℝ} {F G : Profile} {f g : Labels → ℝ}
    {z : Labels} {i j : Fin 2} {t r : ℝ} {J : Set ℝ} {W V : ℝ → ℝ → ℝ}

variable {a b : ℝ → ℝ} {c d k s : ℝ}


/-- Subtract a single time primitive from the first summand, add it
to the second. The remaining freedom is normalized at one space-time
point, so both scalar equations are homogeneous. -/
theorem mixed_iff (ho : IsOpen U) (hc : IsConnected U) (hi : IsOpen I)
    (hj : IsPreconnected I) (hs : s ∈ I) (hr : r ∈ proj 0 U) :
    Good U I F ∧ Equations U I c d cross (diagonals a b) F ↔
      ∃ W V, HeatOn (proj 0 U) I a c W ∧ HeatOn (proj 1 U) I b d V ∧
        W s r = 0 ∧ ∀ t ∈ I, EqOn (F t) (mixed W V t) U := by
  constructor
  · rintro ⟨hf,he⟩
    have hz : ∀ t ∈ I, ∀ z ∈ U, step e₁ (step e₂ (F t)) z = 0 := by
      intro t ht z hz
      have h := (he t ht z hz).2.1
      rw [normal_steps (hf.spatial _ ht _ hz),dot₃] at h
      simp only [cross,Matrix.cons_val,mul_zero,add_zero,zero_add,mul_one] at h
      linarith
    obtain ⟨W,V,hw,hv,hg⟩ := mixed_factor ho hc hi hf hz
    have he' := (mixed_equations hw hv).mp (same_equations ho hi hg he)
    let D := fun t => errorTerm a c W t r
    have hD : ∀ t ∈ I, ContDiffAt ℝ ∞ D t :=
      fun _ ht => error_smooth a c hw (proj_open _ ho) hi ht hr
    let q := fun t => primitive s D t + W s r
    have hq (t) (ht : t ∈ I) : ContDiffAt ℝ ∞ q t :=
      (primitive_smooth hi hj hs hD ht).add contDiffAt_const
    have hd (t) (ht : t ∈ I) : HasDerivAt q (D t) t :=
      (primitive_deriv hi hj hs (fun _ hu => (hD _ hu).continuousAt.continuousWithinAt) ht).add_const _
    have ha (t) (ht : t ∈ I) := two_constants (a := errorTerm a c W t)
      (b := fun y => -errorTerm b d V t y) ho hc.isPreconnected (he' t ht) hr
    refine ⟨shift W (-q),shift V q,shift_solve hw (fun _ ht => (hq _ ht).neg) ?_,
      shift_solve hv hq ?_,?_,?_⟩
    · intro t ht x hx
      rw [(hd t ht).neg.deriv,neg_neg]
      exact (ha _ ht).1 _ hx
    · intro t ht x hx
      rw [(hd t ht).deriv]
      have h₁ : -errorTerm b d V t x = D t := (ha _ ht).2 x hx
      rw [←h₁,neg_neg]
    · simp [shift,q,primitive_start]
    intro t ht z hz
    rw [hg t ht hz]
    simp only [mixed,shift,Pi.neg_apply]
    ring
  rintro ⟨W,V,hw,hv,_,he⟩
  have ht : Equations U I c d cross (diagonals a b) (mixed W V) := by
    apply (mixed_equations hw.good hv.good).mpr
    intro t ht z hz
    simp only [errorTerm,hw.equation t ht _ (mem_proj 0 hz),hv.equation t ht _ (mem_proj 1 hz),
      sub_self,neg_zero]
  exact ⟨(hw.good.mixed hv.good).congr ho hi (fun t ht => (he t ht).symm),
    same_equations ho hi (fun t ht => (he t ht).symm) ht⟩

end Split
end Heat.Flows
