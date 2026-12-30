module

public import Heat.Flows.SheetLaw
public import Heat.Flows.FixedAtlas
public import Heat.Flows.SnapshotWhole

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace TwoSheet
open Heat.Helmholtz.Fiber.Order Heat.Flows.Bivariate

variable {p : Labels} {f g : germs p}

open FiniteHeat Thermal Heat.Helmholtz Heat.Helmholtz.Fiber
variable {B : Set Point} {a b : Scalar} {E : Point → Point → Prop} {x y : Point} {ho : IsOpen B}

open Snapshot Fixed Quadratic
variable {I : Set ℝ} {F G : Scalar}

theorem frames (h : Chart B a b) (hi : IsOpen I) (hx : x ∈ B)
    (hf : slice B a b I F) (hg : slice B a b I G) (hr : regular F G x) :
    ∃ D : Frame B (fibres a b) F G,
      ∀ y ∈ fibre a b B x, y ∈ D.U ∧ regular F G y ∧ pair F G y = pair F G x := by
  obtain ⟨e,_,hm,he⟩ := patch_exists h hi hx hf hg hr
  obtain ⟨hF,bF⟩ := hf.facts h.dom hi
  obtain ⟨hG,bG⟩ := hg.facts h.dom hi
  let U := B ∩ pair a b ⁻¹' e.source
  have ho : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    exact inter_mem (h.dom.mem_nhds hz.1)
      ((pair_continuous (h.left z hz.1).continuousAt (h.right z hz.1).continuousAt)
        (e.open_source.mem_nhds hz.2))
  have hc (z) (hz : z ∈ U) (w) (hw : w ∈ U) (heq : pair F G z = pair F G w) :
      fibres a b z w :=
    e.injOn hz.2 hw.2 ((he z hz.1).trans (heq.trans (he w hw.1).symm))
  refine ⟨⟨U,ho,inter_subset_left,hF.mono inter_subset_left,hG.mono inter_subset_left,hc⟩,?_⟩
  intro y hy
  have hxy := pair_eq_iff.mpr hy.2
  have hr' := (h.global_change (fun _ hz => (hF _ hz).contDiffAt)
    (fun _ hz => (hG _ hz).contDiffAt) bF bG hx hr).2 y hy
  refine ⟨⟨hy.1,show pair a b y ∈ e.source by rw [hxy]; exact hm⟩,hr',?_⟩
  rw [←he y hy.1,hxy,he x hx]

theorem distinct (h : Chart B a b) (hi : IsOpen I) (hx : x ∈ B) (hy : y ∈ fibre a b B x)
    (hf : slice B a b I F) (hg : slice B a b I G) (hr : regular F G x)
    (hn : ¬ ∃ r : ℝ, gram a b x = r • gram a b y) :
    ¬ ∃ r : ℝ, gram F G x = r • gram F G y := by
  obtain ⟨hF,bF⟩ := hf.facts h.dom hi
  obtain ⟨hG,bG⟩ := hg.facts h.dom hi
  obtain ⟨_,_,h₁⟩ := h.fibre_gradient (fun _ hz => (hF _ hz).contDiffAt) bF x
  obtain ⟨_,_,h₂⟩ := h.fibre_gradient (fun _ hz => (hG _ hz).contDiffAt) bG x
  have hm := self_mem_fibre hx a b
  have hd := ((regular_transform (h₁ _ hm) (h₂ _ hm)).mp hr).1
  rintro ⟨r,he⟩
  apply hn
  refine ⟨r,gramAction_inj hd ?_⟩
  rw [map_smul,←gram_transform (h₁ _ hy) (h₂ _ hy),←gram_transform (h₁ _ hm) (h₂ _ hm),he]

end TwoSheet
end Heat.Flows
