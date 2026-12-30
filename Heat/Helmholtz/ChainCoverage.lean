module

public import Heat.Helmholtz.ChainPaths

@[expose] public section

/-! Full continuation of the mode reaches every point of a connected domain. -/

noncomputable section
namespace Heat.Helmholtz.Taylor
open Flows Real Matrix Set Filter MeasureTheory Cyl
open scoped Topology ContDiff

variable {o x y p : Point} {B U : Set Point} {μ ν σ R : ℝ}
  {P Q T S : Jets} {a b c f g : Scalar}

def Continues (U : Set Point) (o : Point) (P : Jets) :=
  ∀ x S, Chain U o P x S → ∀ R, ball x R ⊆ U → Growth S R

def SingleValued (U : Set Point) (o : Point) (P : Jets) :=
  ∀ x S T, Chain U o P x S → Chain U o P x T → extension x S x = extension x T x

structure Global (U : Set Point) (o : Point) (P : Jets) : Prop where
  exists_on : Continues U o P
  agrees : SingleValued U o P

lemma of_global (hf : EigenOn U f μ) (hp : HasFPowerSeriesAt f P o) : Global U o P := by
  constructor
  · intro x S h R hi
    exact necessary (restrict hf hi) (h.series hf hp)
  intro x S T hs ht
  exact ((extension_germ (hs.series hf hp)).trans (extension_germ (ht.series hf hp)).symm).eq_of_nhds

lemma Continues.step (h : Continues U o P) (hm : Mode o P μ) (hs : Chain U o P x S)
    (hi : ball x R ⊆ U) (hy : y ∈ ball x R) :
    ∃ T, Chain U o P y T ∧ extension y T =ᶠ[𝓝 y] extension x S := by
  have hg := h _ _ hs R hi
  obtain ⟨T,ht⟩ := Reg.eigen_analytic (open_ball _ _) ((hs.mode hm).realize hg) _ hy
  exact ⟨T,.move hs hi hy hg ht,extension_germ ht⟩

theorem Continues.reach (h : Continues U o P) (hu : IsOpen U) (hc : IsPreconnected U)
    (ho : o ∈ U) (hm : Mode o P μ) : ∀ x ∈ U, ∃ S, Chain U o P x S := by
  refine connected_propagation hu hc ho ⟨P,.start⟩ ?_
  rintro x R ⟨S,hs⟩ hi y hy
  obtain ⟨T,ht,_⟩ := h.step hm hs hi hy
  exact ⟨T,ht⟩

end Heat.Helmholtz.Taylor
