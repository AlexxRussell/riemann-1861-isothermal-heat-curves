module

public import Heat.Flows.SplitPatch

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


open Heat.Helmholtz.Fiber.Envelope

lemma update_other (hij : i ≠ j) (z y : Labels) :
    Function.update y j (z j) = Function.update z i (y i) := by
  funext k
  have hk : k = i ∨ k = j := by fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all
  rcases hk with rfl | rfl
  · simp [Function.update_of_ne hij]
  simp [Function.update_of_ne (Ne.symm hij)]

/-- A vanishing partial derivative forces one global analytic function
of the remaining coordinate, even when slices are disconnected. -/
theorem factor (ho : IsOpen U) (hc : IsPreconnected U) (hij : i ≠ j)
    (hf : AnalyticOnNhd ℝ f U) (hd : ∀ x ∈ U, step (axis j) f x = 0) :
    ∃ w, AnalyticOnNhd ℝ w (proj i U) ∧ ∀ z ∈ U, f z = w (z i) := by
  apply Heat.Helmholtz.Fiber.Envelope.glue (w := f) ho hc (fun _ _ => open_label i _)
  intro z hz
  obtain ⟨J,hJ,hp,hm,h⟩ := patch ho hz j
  have hz' : Function.update z i (z i) ∈ U := by simpa using hz
  refine ⟨f ∘ Function.update z i,(hf _ hz').comp (update_analytic z i (z i)),?_⟩
  filter_upwards [h] with y hy
  have hd' : ∀ s ∈ J, HasDerivAt (f ∘ Function.update y j) 0 s := by
    intro s hs
    have ha := (hf _ (hy.2 _ hs)).differentiableAt
    exact (ha.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_update y j s)).congr_deriv (hd _ (hy.2 _ hs))
  have hw := constant_on_interval hJ hp hd' (y j) hy.1 _ hm
  simpa only [Function.comp_apply,Function.update_eq_self,update_other hij z y,pick] using hw


theorem factor_profile (ho : IsOpen U) (hc : IsPreconnected U) (hi : IsOpen I) (hij : i ≠ j)
    (hf : Good U I F) (hd : ∀ t ∈ I, ∀ x ∈ U, step (axis j) (F t) x = 0) :
    ∃ W, Good (proj i U) I W ∧ ∀ t ∈ I, ∀ z ∈ U, F t z = W t (z i) := by
  choose! W hW he using (fun t ht => factor ho hc hij (hf.spatial t ht) (hd t ht))
  refine ⟨W,⟨hW,?_⟩,he⟩
  rintro t ht _ ⟨z,hz,rfl⟩
  have hz' : Function.update z i (z i) ∈ U := by simpa using hz
  have hu := update_analytic z i (z i)
  have hv : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => (p.1,Function.update z i p.2)) (t,z i) :=
    contDiffAt_fst.prodMk (hu.contDiffAt.comp (t,z i) contDiffAt_snd)
  apply ((hf.joint t ht _ hz').comp (t,z i) hv).congr_of_eventuallyEq
  filter_upwards [continuousAt_fst.eventually (hi.mem_nhds ht),
    continuousAt_snd.eventually (hu.continuousAt.eventually (ho.mem_nhds hz'))] with p hp hz''
  change W p.1 p.2 = F p.1 (Function.update z i p.2)
  rw [he p.1 hp _ hz'',Function.update_self]

end Split
end Heat.Flows
