module

public import Heat.Flows.SheetRebase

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

theorem transformed (h : Chart B a b) (hi : IsOpen I)
    (hf : slice B a b I F) (hg : slice B a b I G)
    (hp : proportional B (fibres a b) a b) :
    proportional B (fibres a b) F G := by
  intro z hz w hw hzw
  obtain ⟨r,he⟩ := hp z hz w hw hzw
  obtain ⟨hF,bF⟩ := hf.facts h.dom hi
  obtain ⟨hG,bG⟩ := hg.facts h.dom hi
  obtain ⟨_,_,h₁⟩ := h.fibre_gradient (fun _ hh => (hF _ hh).contDiffAt) bF z
  obtain ⟨_,_,h₂⟩ := h.fibre_gradient (fun _ hh => (hG _ hh).contDiffAt) bG z
  have h₃ := self_mem_fibre hz a b
  have h₄ : w ∈ fibre a b B z := ⟨hw,pair_eq_iff.mp (Eq.symm hzw)⟩
  refine ⟨r,?_⟩
  rw [gram_transform (h₁ _ h₃) (h₂ _ h₃),gram_transform (h₁ _ h₄) (h₂ _ h₄),he,map_smul]

theorem changed (h : Chart B a b) (hi : IsOpen I) (hx : x ∈ B) (hy : y ∈ fibre a b B x)
    (hf : slice B a b I F) (hg : slice B a b I G) (hr : regular F G x)
    (hn : gram a b x ≠ gram a b y) :
    gram F G x ≠ gram F G y := by
  obtain ⟨hF,bF⟩ := hf.facts h.dom hi
  obtain ⟨hG,bG⟩ := hg.facts h.dom hi
  obtain ⟨_,_,h₁⟩ := h.fibre_gradient (fun _ hz => (hF _ hz).contDiffAt) bF x
  obtain ⟨_,_,h₂⟩ := h.fibre_gradient (fun _ hz => (hG _ hz).contDiffAt) bG x
  have hm := self_mem_fibre hx a b
  have hd := ((regular_transform (h₁ _ hm) (h₂ _ hm)).mp hr).1
  intro he
  apply hn
  apply gramAction_inj hd
  rw [←gram_transform (h₁ _ hy) (h₂ _ hy),←gram_transform (h₁ _ hm) (h₂ _ hm),he]


/-- If the Gram matrices vary only by scale across identified sheets
and the scale really changes, the sharp first-order count applies. -/
theorem seven (h : Chart B a b) (hc : IsPreconnected B) (hx : x ∈ B)
    (hi : IsOpen I) (hj : IsPreconnected I) (ht : I.Nonempty)
    (hk : ∀ z ∈ B, ∀ v, direction a b z v → small B (fibres a b) I z v 3)
    (hz : ∀ d, ¬ Z₀ B (fibres a b) I a b x d)
    (hb : ¬ B₁ B (fibres a b) I a b x)
    (hp : proportional B (fibres a b) a b)
    (hy : y ∈ fibre a b B x) (hn : gram a b x ≠ gram a b y) :
    FiniteDimensional ℝ (Fields.space h.dom hi (fibres a b)) ∧
      Module.finrank ℝ (Fields.space h.dom hi (fibres a b)) ≤ 7 := by
  refine rank_bound (k := 2) h hc hx hi hj ht hk ?_
  obtain ⟨w,hw⟩ := active h hx hi hj ht (hk x hx) hb
  obtain ⟨u,v,hu,hv,t,ht,s,hs,hr⟩ := local_pair h hx hz
  have hf : slice B a b I (u t) := ⟨u,hu,t,ht,rfl⟩
  have hg : slice B a b I (v s) := ⟨v,hv,s,hs,rfl⟩
  obtain ⟨D,hD⟩ := frames h hi hx hf hg hr
  obtain ⟨L,hl⟩ := section_at (hD x (self_mem_fibre hx _ _)).1 hr rfl
  obtain ⟨M,hm⟩ := section_at (hD y hy).1 (hD y hy).2.1 (hD y hy).2.2
  apply L.two M hc (transformed h hi hf hg hp) _ w hw
  rw [hl,hm]
  exact changed h hi hx hy hf hg hr hn

end TwoSheet
end Heat.Flows
