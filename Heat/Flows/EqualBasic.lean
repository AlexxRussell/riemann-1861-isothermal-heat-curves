module

public import Heat.Flows.SheetSeven
public import Heat.Flows.SnapshotOrbit

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace EqualMetric
open Snapshot Heat.Helmholtz Heat.Helmholtz.Fiber Quadratic Thermal FiniteHeat

variable {B : Set Point} {I : Set ℝ} {a b f g F G : Scalar} {x y d w : Point}

/-- Whole fibres preserve the Gram matrix. Two spatial profiles,
possibly taken from different solutions, are regular at each point. -/
structure Data (B : Set Point) (a b : Scalar) extends Chart B a b where
  conn : IsPreconnected B
  same : ∀ x ∈ B, ∀ y ∈ B, fibres a b x y → gram a b x = gram a b y
  labels : ∀ x ∈ B, ∃ F G, stable B (fibres a b) F ∧ stable B (fibres a b) G ∧ regular F G x

theorem of_rank (h : Chart B a b) (hc : IsPreconnected B) (hi : IsOpen I)
    (hz : ∀ x ∈ B, ∀ d, ¬ Fixed.Z₀ B (fibres a b) I a b x d)
    (he : ∀ x ∈ B, ∀ y ∈ B, fibres a b x y → gram a b x = gram a b y) : Data B a b := by
  refine ⟨h,hc,he,?_⟩
  intro x hx
  obtain ⟨u,v,hu,hv,t,ht,s,hs,hr⟩ := Fixed.local_pair h hx (hz _ hx)
  exact ⟨_,_,hu.slice h.dom hi ht,hv.slice h.dom hi hs,hr⟩

def gamma (F G : Scalar) : Scalar := fun x => gradient F x ⬝ᵥ gradient G x

variable (h : Data B a b)
include h

lemma sameGram (hf : spatial B (fibres a b) f) (hg : spatial B (fibres a b) g)
    (hx : x ∈ B) (hy : y ∈ B) (he : fibres a b x y) : gram f g x = gram f g y := by
  obtain ⟨_,_,h₁⟩ := h.toChart.fibre_gradient (fun _ hz => (hf.1 _ hz).contDiffAt) hf.2 x
  obtain ⟨_,_,h₂⟩ := h.toChart.fibre_gradient (fun _ hz => (hg.1 _ hz).contDiffAt) hg.2 x
  have h₃ := self_mem_fibre hx a b
  have h₄ : y ∈ fibre a b B x := ⟨hy,pair_eq_iff.mp (Eq.symm he)⟩
  rw [gram_transform (h₁ _ h₃) (h₂ _ h₃),gram_transform (h₁ _ h₄) (h₂ _ h₄),
    h.same _ hx _ hy he]

lemma closed (hf : spatial B (fibres a b) f) (hg : spatial B (fibres a b) g) :
    spatial B (fibres a b) (gamma f g) :=
  ⟨fun _ hx => anaDot (anaGrad (hf.1 _ hx)) (anaGrad (hg.1 _ hx)),
    fun _ hx _ hy he => congrFun (sameGram h hf hg hx hy he) 1⟩

lemma regular_across (hf : spatial B (fibres a b) f) (hg : spatial B (fibres a b) g)
    (hx : x ∈ B) (hy : y ∈ B) (he : fibres a b x y) (hr : regular f g x) :
    regular f g y :=
  (h.toChart.global_change (fun _ hz => (hf.1 _ hz).contDiffAt)
    (fun _ hz => (hg.1 _ hz).contDiffAt) hf.2 hg.2 hx hr).2 y ⟨hy,pair_eq_iff.mp (Eq.symm he)⟩

lemma vertical (hf : spatial B (fibres a b) f) (hg : spatial B (fibres a b) g)
    (hF : spatial B (fibres a b) F) (hx : x ∈ B) (hr : regular f g x) : Z f g F x = 0 := by
  have arc_of {c} (hc : spatial B (fibres a b) c) : basicOnArcs a b B c :=
    arcs_iff.mp (fun _ hz _ hw he => hc.2 _ hz _ hw (pair_eq_iff.mpr (on_arc he).2).symm)
  apply Z_of_arc_constant h.dom hx (hf.1 _ hx) (hg.1 _ hx) (hF.1 _ hx)
  rw [← (h.toChart.change (fun _ ht => (hf.1 _ ht).contDiffAt)
    (fun _ ht => (hg.1 _ ht).contDiffAt) (arc_of hf) (arc_of hg) hx hr).1]
  exact fun z hz => arc_of hF x hx _ hz _ (mem_arc _ _ hx)


end EqualMetric
end Heat.Flows
