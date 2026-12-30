module

public import Heat.Flows.HeatUniform
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Thermal
open scoped NNReal ENNReal

open scoped ContDiff

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : Point → E} {p : Point}

def dir (i : Fin 3) (F : Point → E) (x : Point) : E := fderiv ℝ F x (Pi.single i 1)

def traceLap (F : Point → E) : Point → E :=
  dir 0 (dir 0 F) + dir 1 (dir 1 F) + dir 2 (dir 2 F)

lemma ana_dir (h : AnalyticAt ℝ F p) (i : Fin 3) : AnalyticAt ℝ (dir i F) p :=
  (h.fderiv.contDiffAt.clm_apply contDiffAt_const).analyticAt

lemma ana_trace (h : AnalyticAt ℝ F p) : AnalyticAt ℝ (traceLap F) p :=
  ((ana_dir (ana_dir h 0) 0).add (ana_dir (ana_dir h 1) 1)).add (ana_dir (ana_dir h 2) 2)

omit [CompleteSpace E] in
lemma dir_post (h : AnalyticAt ℝ F p) (L : E →L[ℝ] ℝ) (i : Fin 3) :
    coordinate i (L ∘ F) p = L (dir i F p) := by
  have hd := L.hasFDerivAt.comp p h.differentiableAt.hasFDerivAt
  rw [coordinate,(partial_at hd.differentiableAt i).deriv,hd.fderiv]
  rfl

lemma trace_post (h : AnalyticAt ℝ F p) (L : E →L[ℝ] ℝ) :
    laplacian (L ∘ F) p = L (traceLap F p) := by
  have h₁ (i : Fin 3) : coordinate i (L ∘ F) =ᶠ[𝓝 p] L ∘ dir i F :=
    h.eventually_analyticAt.mono (fun _ hx => dir_post hx L i)
  have h₂ (i : Fin 3) := (coord_congr (h₁ i) i).trans (dir_post (ana_dir h i) L i)
  simp only [laplacian,Pi.add_apply,traceLap,h₂,map_add]

lemma norm_dir (h : AnalyticAt ℝ F p) (i : Fin 3) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (dir i F) p‖ ≤ ‖iteratedFDeriv ℝ (n+1) F p‖ := by
  have hh := norm_iteratedFDeriv_clm_apply_const (c := (Pi.single i 1 : Point))
    (h.fderiv.contDiffAt (n := n)) le_rfl
  rw [norm_iteratedFDeriv_fderiv] at hh
  have hn : ‖(Pi.single i 1 : Point)‖ = 1 := by rw [Pi.norm_single,norm_one]
  rw [hn,one_mul] at hh
  exact hh

lemma norm_trace (h : AnalyticAt ℝ F p) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (traceLap F) p‖ ≤ 3 * ‖iteratedFDeriv ℝ (n+2) F p‖ := by
  have hh (i : Fin 3) := (norm_dir (ana_dir h i) i n).trans (norm_dir h i (n+1))
  have hd (i : Fin 3) := (ana_dir (ana_dir h i) i).contDiffAt (n := n)
  rw [traceLap,iteratedFDeriv_add_apply (f := dir 0 (dir 0 F) + dir 1 (dir 1 F)) ((hd 0).add (hd 1)) (hd 2),
    iteratedFDeriv_add_apply (hd 0) (hd 1)]
  apply (norm_add_le _ _).trans
  apply (add_le_add (norm_add_le _ _) le_rfl).trans
  linarith [hh 0,hh 1,hh 2]

end

end Thermal
end Heat.Flows
