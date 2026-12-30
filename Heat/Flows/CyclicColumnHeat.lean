module

public import Heat.Flows.CyclicColumnOn

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Cyclic
open Snapshot FiniteHeat

variable {n d : ℕ} {G : Coeff n →ₗ[ℝ] Point} {A : Coeff n →L[ℝ] Coeff n}
    {v : Coeff n} {x : Point} {E : Point → Point → Prop} {B : Set Point}
    {ho : IsOpen B} {I : Set ℝ} {a b : Scalar} {u : ℝ → Scalar}

open Thermal
variable {H : Point → Coeff n} {c : Coeff n} {t : ℝ}

def observeAt (A : Coeff n →L[ℝ] Coeff n) (i : Fin n) (s : ℝ) :=
  (ContinuousLinearMap.proj i : Coeff n →L[ℝ] ℝ).comp (NormedSpace.exp (s • A))

lemma ColumnOn.lap (h : ColumnOn B E A H) (hx : x ∈ B) (i : Fin n) (s : ℝ) :
    laplacian (mode A H i s) x = observeAt A i s (A (H x)) := by
  change laplacian (observeAt A i s ∘ H) x = _
  rw [trace_linear (h.smooth x hx),h.trace hx]

lemma observeAt_analytic (A : Coeff n →L[ℝ] Coeff n) (i : Fin n) (s : ℝ) :
    AnalyticAt ℝ (observeAt A i) s := by
  have hs : AnalyticAt ℝ (fun t : ℝ => t • A) s :=
    analyticAt_id.smul analyticAt_const
  exact (contDiffAt_const.clm_comp ((NormedSpace.exp_analytic _).comp hs).contDiffAt).analyticAt

lemma ColumnOn.caloric (h : ColumnOn B E A H) (i : Fin n) :
    CaloricOn B univ (mode A H i) := by
  intro s _ x hx
  refine ⟨(observeAt A i s).contDiff.contDiffAt.comp x (h.smooth x hx),?_⟩
  rw [h.lap hx i s]
  have hd := (hasDerivAt_exp_smul_const A s).clm_apply (hasDerivAt_const s (H x))
  rw [map_zero,add_zero] at hd
  exact (ContinuousLinearMap.proj i : Coeff n →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt s hd

lemma ColumnOn.solves (h : ColumnOn B E A H) (ho : IsOpen B) (i : Fin n) :
    FiniteHeat.solves B E univ (mode A H i) := by
  refine ⟨(h.caloric i).classical ho isOpen_univ ?_,?_⟩
  · intro s _ x hx
    exact ((observeAt_analytic A i s).contDiffAt.comp (s,x) contDiffAt_fst).clm_apply
      (((h.smooth x hx).of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)).comp (s,x) contDiffAt_snd)
  intro s _ x hx y hy hxy
  rw [mode,mode,h.basic x hx y hy hxy]

lemma ColumnOn.spatial (h : ColumnOn B E A H) (ho : IsOpen B) (i : Fin n) :
    FiniteHeat.spatial B E (fun y => H y i) := by
  have he : (fun y => H y i) = mode A H i 0 := by ext y; rw [mode,evolve_zero]
  rw [he]
  exact ⟨(h.solves ho i).1.spatial_analytic ho isOpen_univ _ (mem_univ _),
    (h.solves ho i).2 _ (mem_univ _)⟩

end Cyclic
end Heat.Flows
