module

public import Heat.Flows.SnapshotExp

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Snapshot
open Heat.Helmholtz

variable {B U : Set Point} {I : Set ℝ} {a b f g c : Scalar} {p x : Point} {u : ℝ → Scalar}

def area (v w : Point) := v 0*w 1 - v 1*w 0

def cyclic (P Q v : Point) := area v (action P Q v) ≠ 0

variable {P Q v : Point} {W : ℝ → Point} {t : ℝ}

lemma area_deriv {V : ℝ → Point} {w : Point}
    (h : HasDerivAt V v t) (k : HasDerivAt W w t) :
    HasDerivAt (fun s => area (V s) (W s)) (area v (W t) + area (V t) w) t := by
  rw [hasDerivAt_pi] at h k
  apply (((h 0).fun_mul (k 1)).fun_sub ((h 1).fun_mul (k 0))).congr_deriv
  unfold area
  ring

lemma abel (P Q v : Point) (t : ℝ) :
    area (evolve (action P Q) v t) (action P Q (evolve (action P Q) v t)) =
      area v (action P Q v) * exp ((P 0+Q 1)*t) := by
  let A := action P Q
  let W := evolve A v
  let D := fun s => area (W s) (A (W s))
  have h (s : ℝ) (_ : s ∈ (univ : Set ℝ)) :
      HasDerivAt D ((P 0+Q 1)*D s) s := by
    have hw : HasDerivAt W (A (W s)) s := evolve_deriv _ _ _
    have hh : HasDerivAt (fun t => A (W t)) (A (A (W s))) s :=
      A.hasFDerivAt.comp_hasDerivAt s hw
    apply (area_deriv hw hh).congr_deriv
    simp only [D,area,A,action_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  obtain ⟨c,hc⟩ := exponential_ode isOpen_univ isPreconnected_univ (mem_univ 0) h
  have he : area v (A v) = c := by simpa [D,W,evolve_zero] using hc 0 (mem_univ _)
  exact (hc t (mem_univ _)).trans (congrArg (fun r => r*exp ((P 0+Q 1)*t)) he.symm)

lemma evolve_cyclic (P Q v : Point) (t : ℝ) :
    cyclic P Q (evolve (action P Q) v t) ↔ cyclic P Q v := by
  simp [cyclic,abel,exp_ne_zero]

/-- In a nonempty interval, a nonzero area with the time derivative
forces two distinct snapshots with nonzero area. -/
lemma cyclic_pair (hi : IsOpen I) (ht : t ∈ I) (hv : cyclic P Q v) :
    ∃ s ∈ I, area (evolve (action P Q) v t) (evolve (action P Q) v s) ≠ 0 := by
  let W := evolve (action P Q) v
  by_contra! h
  have he : (fun s => area (W t) (W s)) =ᶠ[𝓝 t] (fun _ => 0) :=
    (hi.eventually_mem ht).mono h
  have hd := area_deriv (hasDerivAt_const t (W t)) (evolve_deriv (action P Q) v t)
  have hn := hd.unique ((hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq he)
  have hz (w : Point) : area 0 w = 0 := by simp [area]
  rw [hz,zero_add] at hn
  exact ((evolve_cyclic P Q v t).mpr hv) hn


lemma area_zero (hv : ¬ cyclic P Q v) {t : ℝ} (ht : evolve (action P Q) v t 0 ≠ 0)
    (y : ℝ) : area (evolve (action P Q) v t) (evolve (action P Q) v y) = 0 := by
  let A := action P Q
  let W := evolve A v
  have ha (i : Fin 3) (s : ℝ) : AnalyticAt ℝ (fun x => W x i) s :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).analyticAt _).comp
      (evolve_analytic A v s)
  obtain ⟨l,r,h₀,h₁⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    ((ha 0 t).continuousAt.eventually_ne ht)
  let f (s : ℝ) := W s 1 / W s 0
  have hd (s) (hs : s ∈ Ioo l r) : HasDerivAt f 0 s := by
    have hw := hasDerivAt_pi.mp (evolve_deriv A v s)
    have hz : area (W s) (A (W s)) = 0 := not_not.mp fun he =>
      hv ((evolve_cyclic P Q v s).mp he)
    apply ((hw 1).fun_div (hw 0) (h₁ hs)).congr_deriv
    apply div_eq_zero_iff.mpr
    left
    change A (W s) 1 * W s 0 - W s 1 * A (W s) 0 = 0
    rwa [mul_comm (A (W s) 1)]
  have he : (fun s => area (W t) (W s)) =ᶠ[𝓝 t] (fun _ => 0) := by
    filter_upwards [isOpen_Ioo.mem_nhds h₀] with s hs
    have hu := constant_on_interval isOpen_Ioo isPreconnected_Ioo hd s hs t h₀
    have hq := (div_eq_div_iff (h₁ hs) ht).mp hu
    unfold area
    linear_combination hq
  have hh : AnalyticOnNhd ℝ (fun s => area (W t) (W s)) univ := fun s _ =>
    (analyticAt_const.mul (ha 1 s)).sub (analyticAt_const.mul (ha 0 s))
  exact hh.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (mem_univ t) he (mem_univ y)

lemma pair_cyclic {s : ℝ}
    (hn : area (evolve (action P Q) v t) (evolve (action P Q) v s) ≠ 0) :
    cyclic P Q v := by
  by_contra hv
  by_cases ht : evolve (action P Q) v t 0 = 0
  · by_cases hs : evolve (action P Q) v s 0 = 0
    · exact hn (by simp [area,ht,hs])
    have he := area_zero hv hs t
    apply hn
    unfold area at he ⊢
    linear_combination -he
  exact hn (area_zero hv ht s)

lemma span_of_areas {s : ℝ} (h : Chart B a b) (hx : x ∈ B) (hs : s ∈ I) (ht : t ∈ I)
    (hd : area (W s) (W t) ≠ 0) :
    Spanning (fun r => eval a b (W r)) I x := by
  have hr := (regular_transform (eval_gradient h hx (W s))
    (eval_gradient h hx (W t))).mpr ⟨hd,h.reg _ hx⟩
  let V := Submodule.span ℝ ((fun r => gradient (eval a b (W r)) x) '' I)
  have h₁ : V ≤ Submodule.span ℝ {gradient a x,gradient b x} := by
    unfold V
    rw [Submodule.span_le]
    rintro _ ⟨r,_,rfl⟩
    exact Submodule.mem_span_pair.mpr ⟨_,_,(eval_gradient h hx (W r)).symm⟩
  have h₂ : Submodule.span ℝ {gradient (eval a b (W s)) x,gradient (eval a b (W t)) x} ≤ V := by
    apply Submodule.span_mono
    exact insert_subset (mem_image_of_mem _ hs) (singleton_subset_iff.mpr (mem_image_of_mem _ ht))
  exact le_antisymm ((Submodule.finrank_mono h₁).trans_eq (rank_of_regular (h.reg _ hx)))
    ((rank_of_regular hr).symm.trans_le (Submodule.finrank_mono h₂))

theorem solution_spans (h : Chart B a b) (hx : x ∈ B) (hi : IsOpen I)
    (hn : I.Nonempty) : Spanning (solution a b P Q v) I x ↔ cyclic P Q v := by
  constructor
  · intro hh
    obtain ⟨s,_,t,_,hr⟩ := spanning_pair hh
    exact pair_cyclic (s := t) (t := s) (((regular_transform
      (eval_gradient h hx (evolve (action P Q) v s))
      (eval_gradient h hx (evolve (action P Q) v t))).mp hr).1)
  intro hv
  obtain ⟨s,hs⟩ := hn
  obtain ⟨t,ht,ht'⟩ := cyclic_pair hi hs hv
  exact span_of_areas h hx hs ht ht'

end Snapshot
end Heat.Flows
