module

public import Heat.Flows.FixedInverse

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Fixed
open Snapshot Heat.Helmholtz Quadratic Thermal FiniteHeat

variable {B : Set Point} {I : Set ℝ} {a b : Scalar} {p d : Point} {u : ℝ → Scalar}
    {E : Point → Point → Prop} {t s : ℝ}

/-- A temperature snapshot of a solution with the prescribed full fibres. -/
def slice (B : Set Point) (a b : Scalar) (I : Set ℝ) (f : Scalar) : Prop :=
  ∃ u, solves B (fibres a b) I u ∧ ∃ t ∈ I, u t = f

/-- Local coordinates on the quotient given by two snapshots, possibly
from different solutions. No choice of preferred sheet is built in. -/
def Patch (B : Set Point) (a b : Scalar) (I : Set ℝ)
    (e : OpenPartialHomeomorph Labels Labels) : Prop :=
  ∃ f g, slice B a b I f ∧ slice B a b I g ∧
    (∀ x ∈ B, e (pair a b x) = pair f g x) ∧
    ∀ z ∈ e.source, ∃ x ∈ B, pair a b x = z ∧ regular f g x

variable {f g : Scalar} {e : OpenPartialHomeomorph Labels Labels}

lemma slice.facts (hf : slice B a b I f) (ho : IsOpen B) (hi : IsOpen I) :
    AnalyticOnNhd ℝ f B ∧ basicOnFibres a b B f := by
  obtain ⟨u,hu,t,ht,rfl⟩ := hf
  exact ⟨hu.1.spatial_analytic ho hi t ht,hu.2 t ht⟩

lemma Patch.subset (he : Patch B a b I e) : e.source ⊆ pair a b '' B := by
  obtain ⟨f,g,_,_,_,hh⟩ := he
  intro z hz
  obtain ⟨x,hx,rfl,_⟩ := hh z hz
  exact mem_image_of_mem _ hx

theorem patch_exists (h : Chart B a b) (hi : IsOpen I) (hp : p ∈ B)
    (hf : slice B a b I f) (hg : slice B a b I g) (hr : regular f g p) :
    ∃ e, Patch B a b I e ∧ pair a b p ∈ e.source ∧
      ∀ x ∈ B, e (pair a b x) = pair f g x := by
  obtain ⟨af,bf⟩ := hf.facts h.dom hi
  obtain ⟨ag,bg⟩ := hg.facts h.dom hi
  obtain ⟨F,hF,he⟩ := global_profile h.dom h.left h.right h.reg
    (fun _ hx => (af _ hx).contDiffAt) bf
  obtain ⟨G,hG,he'⟩ := global_profile h.dom h.left h.right h.reg
    (fun _ hx => (ag _ hx).contDiffAt) bg
  let W : Labels → Labels := fun z => ![F z,G z]
  have hw : ContDiffAt ℝ 2 W (pair a b p) := by
    apply contDiffAt_pi.mpr
    intro i
    fin_cases i
    · exact hF _ (mem_image_of_mem _ hp)
    · exact hG _ (mem_image_of_mem _ hp)
  have hh (x) (hx : x ∈ B) : pair f g x = W (pair a b x) := by
    unfold pair
    rw [he _ hx,he' _ hx]
    rfl
  obtain ⟨e,hE,hm⟩ := inverse h hp (af _ hp).contDiffAt (ag _ hp).contDiffAt hr hw
    ((h.dom.eventually_mem hp).mono hh)
  have hu : ∀ᶠ x in 𝓝 p, regular f g x :=
    (anaTangent (af _ hp) (ag _ hp)).continuousAt.eventually_ne hr
  obtain ⟨U,hU,ho,hp'⟩ := mem_nhds_iff.mp ((h.dom.eventually_mem hp).and hu)
  have hs : U ⊆ B := fun _ hx => (hU hx).1
  have hop := labels_open ho (fun _ hx => h.left _ (hs hx))
    (fun _ hx => h.right _ (hs hx)) (fun _ hx => h.reg _ (hs hx))
  have hall (x) (hx : x ∈ B) : e (pair a b x) = pair f g x := by rw [hE,hh x hx]
  refine ⟨e.restrOpen _ hop,⟨f,g,hf,hg,hall,?_⟩,⟨hm,mem_image_of_mem _ hp'⟩,hall⟩
  rintro _ ⟨_,x,hx,rfl⟩
  exact ⟨x,hs hx,rfl,(hU hx).2⟩

theorem atlas (h : Chart B a b) (hi : IsOpen I)
    (hz : ∀ p ∈ B, ∀ d, ¬ Z₀ B (fibres a b) I a b p d) :
    ∀ z ∈ pair a b '' B, ∃ e, Patch B a b I e ∧ z ∈ e.source := by
  rintro _ ⟨p,hp,rfl⟩
  obtain ⟨u,v,hu,hv,t,ht,s,hs,hr⟩ := local_pair h hp (hz p hp)
  obtain ⟨e,he,hm,_⟩ := patch_exists h hi hp ⟨u,hu,t,ht,rfl⟩ ⟨v,hv,s,hs,rfl⟩ hr
  exact ⟨e,he,hm⟩

end Fixed
end Heat.Flows
