module

public import Heat.Flows.TranslateFactor

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Transnormal
open Quadratic Thermal Bivariate Split FiniteHeat Heat.Helmholtz
open scoped ContDiff

variable {B U : Set Point} {a b f : Scalar} {x : Point} {I J : Set ℝ} {u : ℝ → Scalar}
    {E : Point → Point → Prop} {A : Labels → Point} {W : Labels → Labels}
    {p : Labels} {F : Labels → ℝ} {t s : ℝ} {L M : ℝ → ℝ → ℝ}


namespace Translation
variable {l m n z : ℝ → ℝ} {k d μ α β γ δ : ℝ} {v w : Coeff 4}

variable {P : Model}

def slice (P : Model) (a b : Scalar) (v : Coeff 4) (x : Point) :=
  form P.shape v (a x) (b x)

lemma info (h : Chart P B a b) (hc : IsConnected B) :
    IsOpen (a '' B) ∧ IsConnected (a '' B) := by
  obtain ⟨ho,hs⟩ := Transnormal.image h hc.isPreconnected
  rw [← fst_image a b]
  exact ⟨proj_open 0 ho,proj_connected 0 ⟨hc.nonempty.image _,hs⟩⟩

theorem expansion (h : Chart P B a b) (hc : IsConnected B)
    (he : Six.Pencil.Fits B a b E) (hf : stable B E f) :
    ∃ v : Coeff 4, EqOn f (slice P a b v) B := by
  have hg := hf.includes he.lower
  have hh := hc.isPreconnected
  obtain ⟨l,m,hl,hm,hu⟩ := decompose h hh hg.spatial.1 (arcs_iff.mp hg.spatial.2)
    (arcs_iff.mp hg.lap.spatial.2)
  obtain ⟨n,z,_,_,hw⟩ := decompose h hh hg.lap.spatial.1 (arcs_iff.mp hg.lap.spatial.2)
    (arcs_iff.mp hg.lap.lap.spatial.2)
  have hs (s) (hs : s ∈ a '' B) := force (n := n) (z := z) h hh hl hm
    (show EqOn f (sectionAt a b l m) B from fun y hy => hu y hy) (fun y hy => hw y hy) hs
  obtain ⟨ho,hj⟩ := info h hc
  obtain ⟨A,C,h₁⟩ := linear_factor ho hj hl (fun _ hs' => (hs _ hs').1)
  obtain ⟨D,F,h₂⟩ := shape_factor P ho hj hm (fun _ hs' => (hs _ hs').2)
  refine ⟨![A,C,D,F],fun x hx => ?_⟩
  rw [hu _ hx,h₁ _ (mem_image_of_mem _ hx),h₂ _ (mem_image_of_mem _ hx)]
  rfl

lemma l_analytic (s : ℝ) (v : Coeff 4) : AnalyticAt ℝ (fun r => v 0 + v 1*r) s :=
  analyticAt_const.add (analyticAt_const.mul analyticAt_id)

lemma m_analytic (P : Model) (s : ℝ) (v : Coeff 4) :
    AnalyticAt ℝ (fun r => v 2 + v 3*P.shape r) s :=
  analyticAt_const.add (analyticAt_const.mul (P.analytic s))

lemma slice_spatial (h : Chart P B a b) (he : Six.Pencil.Fits B a b E) (v : Coeff 4) :
    spatial B E (slice P a b v) := by
  refine ⟨?_,?_⟩
  · intro x hx
    exact ((l_analytic (a x) v).comp (h.first x hx)).add
      ((h.second x hx).mul ((m_analytic P (a x) v).comp (h.first x hx)))
  intro x hx y hy e
  obtain ⟨h₁,h₂⟩ := pair_eq_iff.mp (he.upper _ hx _ hy e)
  rw [slice,slice,h₁,h₂]

end Translation
end Transnormal
end Heat.Flows
