module

public import Heat.Flows.FixedProjection
public import Heat.Flows.TimeGeneric

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Fixed
open Snapshot Heat.Helmholtz Quadratic Thermal FiniteHeat

variable {B : Set Point} {I : Set ℝ} {a b : Scalar} {p d : Point} {u : ℝ → Scalar}
    {E : Point → Point → Prop} {t s : ℝ}

open TimeSpace

lemma invariant (ho : IsOpen B) (hi : IsOpen I) (hp : p ∈ B) :
    closed (traces B E I p d) := by
  apply closed_span
  rintro _ ⟨u,hu,rfl⟩
  refine ⟨signal (timeLap u) I p d,⟨_,hu.lap ho hi,rfl⟩,fun t => ?_⟩
  apply (value_deriv ho hi hu.1 hp t.property d).congr_of_eventuallyEq
  filter_upwards [hi.eventually_mem t.property] with s hs
  exact inside hs

lemma sum_signal (u : ℝ → Scalar) (I : Set ℝ) (p d e : Point) (r : ℝ) :
    signal u I p (d + r • e) = signal u I p d + r • signal u I p e := by
  funext t
  simp [signal,value,dotProduct_add,dotProduct_smul]

lemma sum_le (B : Set Point) (E : Point → Point → Prop) (I : Set ℝ) (p d e : Point) (r : ℝ) :
    traces B E I p (d + r • e) ≤ traces B E I p d ⊔ traces B E I p e := by
  apply Submodule.span_le.mpr
  rintro _ ⟨u,hu,rfl⟩
  rw [sum_signal]
  exact Submodule.mem_sup.mpr ⟨_,trace_mem hu _ _,_,Submodule.smul_mem _ r (trace_mem hu _ _),rfl⟩

lemma two_sums (B : Set Point) (E : Point → Point → Prop) (I : Set ℝ)
    (p d e : Point) {r s : ℝ} (hrs : r ≠ s) :
    traces B E I p (d + r • e) ⊔ traces B E I p (d + s • e) =
      traces B E I p d ⊔ traces B E I p e := by
  apply le_antisymm (sup_le (sum_le _ _ _ _ _ _ _) (sum_le _ _ _ _ _ _ _))
  let S := traces B E I p (d + r • e) ⊔ traces B E I p (d + s • e)
  have hl (u) (hu : solves B E I u) : signal u I p d + r • signal u I p e ∈ S := by
    rw [←sum_signal]
    exact (le_sup_left : traces B E I p (d + r • e) ≤ S) (trace_mem hu _ _)
  have hv (u) (hu : solves B E I u) : signal u I p e ∈ S := by
    have hm : signal u I p d + s • signal u I p e ∈ S := by
      rw [←sum_signal]
      exact (le_sup_right : traces B E I p (d + s • e) ≤ S) (trace_mem hu _ _)
    have he := S.smul_mem (r-s)⁻¹ (S.sub_mem (hl u hu) hm)
    rw [add_sub_add_left_eq_sub,←sub_smul,inv_smul_smul₀ (sub_ne_zero.mpr hrs)] at he
    exact he
  apply sup_le <;> apply Submodule.span_le.mpr <;> rintro _ ⟨u,hu,rfl⟩
  · have he := S.sub_mem (hl u hu) (S.smul_mem r (hv u hu))
    rw [add_sub_cancel_right] at he
    exact he
  exact hv u hu


/-- The epsilon lemma for a fixed pair of directions. Outside a finite
exceptional set the time traces in the mixed direction equal their sum. -/
theorem epsilon {e : Point} (ho : IsOpen B) (hp : p ∈ B) (hi : IsOpen I)
    (hc : IsPreconnected I) (ht : t ∈ I) [FiniteDimensional ℝ (traces B E I p d)]
    [FiniteDimensional ℝ (traces B E I p e)] :
    {r : ℝ | traces B E I p (d + r • e) ≠ traces B E I p d ⊔ traces B E I p e}.Finite :=
  exceptional hi hc ht ((invariant ho hi hp).sup (invariant ho hi hp))
    (fun r => traces B E I p (d + r • e)) (sum_le B E I p d e)
    (fun _ => invariant ho hi hp) (fun _ _ => two_sums B E I p d e)

lemma dual_directions (h : regular a b p) :
    ∃ d e, projection a b p d = e₁ ∧ projection a b p e = e₂ := by
  obtain ⟨d,hd⟩ := onto h e₁
  obtain ⟨e,he⟩ := onto h e₂
  exact ⟨d,e,hd,he⟩

theorem joint_rank {e : Point} {n : ℕ} (ho : IsOpen B) (hp : p ∈ B)
    (hi : IsOpen I) (hc : IsPreconnected I) (ht : t ∈ I)
    (hd : projection a b p d = e₁) (he : projection a b p e = e₂)
    (hm : ∀ v, direction a b p v → small B E I p v n) :
    FiniteDimensional ℝ ↥(traces B E I p d ⊔ traces B E I p e) ∧
    Module.finrank ℝ ↥(traces B E I p d ⊔ traces B E I p e) ≤ n := by
  have hd₁ : gradient a p ⬝ᵥ d = 1 := congrFun hd 0
  have he₁ : gradient a p ⬝ᵥ e = 0 := congrFun he 0
  have he₂ : gradient b p ⬝ᵥ e = 1 := congrFun he 1
  have h₁ := (hm d (Or.inl (by rw [hd₁]; exact one_ne_zero))).1
  have h₂ := (hm e (Or.inr (by rw [he₂]; exact one_ne_zero))).1
  obtain ⟨r,hr⟩ := (epsilon (E := E) (d := d) (e := e) ho hp hi hc ht).exists_notMem
  have hsum : traces B E I p (d + r • e) = traces B E I p d ⊔ traces B E I p e :=
    not_not.mp hr
  rw [←hsum]
  exact hm _ (Or.inl (by simp [dotProduct_add,dotProduct_smul,hd₁,he₁]))

end Fixed
end Heat.Flows
