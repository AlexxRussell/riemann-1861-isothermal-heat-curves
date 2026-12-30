module

public import Heat.Flows.SplitAdjust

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


def column (d : ℝ) (W V : ℝ → ℝ → ℝ) : Profile := affine (adjust d W V) V

/-- The shear d t removes the off-diagonal drift. It commutes with
the second spatial derivative exactly as needed when d k = 0. -/
theorem column_iff (ho : IsOpen U) (hc : IsPreconnected U) (hi : IsOpen I)
    (hd : d*k = 0) :
    Good U I F ∧ Equations U I c d last (col a k) F ↔
      ∃ W V, HeatOn (proj 0 U) I a c W ∧ HeatOn (proj 0 U) I a (c+2*k) V ∧
        ∀ t ∈ I, EqOn (F t) (column d W V t) U := by
  constructor
  · rintro ⟨hf,he⟩
    have hz : ∀ t ∈ I, ∀ z ∈ U, step e₂ (step e₂ (F t)) z = 0 := by
      intro t ht z hz
      have h := (he t ht z hz).2.1
      rw [normal_steps (hf.spatial _ ht _ hz),dot₃] at h
      simpa only [last,Matrix.cons_val,mul_zero,add_zero,zero_add,mul_one] using h
    obtain ⟨W,V,hw,hv,hg⟩ := affine_factor ho hc hi hf hz
    obtain ⟨hw',hv'⟩ := (equations_affine ho hw hv).mp (same_equations ho hi hg he)
    refine ⟨adjust (-d) W V,V,⟨hw.adjusted hv _,?_⟩,hv',?_⟩
    · intro t ht x hx
      apply sub_eq_zero.mp
      rw [adjust_time hw hv' (by rw [neg_mul,hd,neg_zero]) ht hx,hw' t ht x hx]
      ring
    unfold column
    rwa [adjust_inverse]
  rintro ⟨W,V,hw,hv,he⟩
  have hg := hw.good.adjusted hv.good d
  have ht : Equations U I c d last (col a k) (column d W V) := by
    refine (equations_affine ho hg hv.good).mpr ⟨?_,hv⟩
    intro t ht x hx
    have hz := adjust_time hw.good hv hd ht hx
    rw [hw.equation t ht x hx,sub_self,zero_add] at hz
    linarith
  exact ⟨(hg.affine hv.good).congr ho hi (fun t ht => (he t ht).symm),
    same_equations ho hi (fun t ht => (he t ht).symm) ht⟩

theorem column_unique {W' V' : ℝ → ℝ → ℝ} (ho : IsOpen U)
    (he : ∀ t ∈ I, EqOn (column d W V t) (column d W' V' t) U) :
    ∀ t ∈ I, ∀ x ∈ proj 0 U, W t x = W' t x ∧ V t x = V' t x := by
  intro t ht x hx
  obtain ⟨e,f⟩ := separate (w := adjust d W V t) (v := V t) (p := adjust d W' V' t)
    (q := V' t) ho (fun _ hz => he t ht hz) x hx
  unfold adjust at e
  rw [f] at e
  exact ⟨add_right_cancel e,f⟩

end Split
end Heat.Flows
