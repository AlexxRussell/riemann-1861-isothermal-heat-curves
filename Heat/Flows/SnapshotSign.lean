module

public import Heat.Flows.SnapshotSheet
public import Heat.Flows.SnapshotWhole

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Snapshot
open Heat.Helmholtz

variable {B U : Set Point} {I : Set ℝ} {a b f g c : Scalar} {p x : Point} {u : ℝ → Scalar}

/-- Determinant of the symmetric two-by-two matrix with entries
(v₀,v₁,v₂). -/
def disc (v : Point) : ℝ := v 0 * v 2 - v 1 ^ 2

lemma disc_smul (r : ℝ) (v : Point) : disc (r • v) = r^2 * disc v := by
  simp only [disc,Pi.smul_apply,smul_eq_mul]
  ring

theorem disc_transform (r s t v : ℝ) (w : Point) :
    disc (gramAction r s t v w) = (r*v-s*t)^2 * disc w := by
  simp only [disc,gramAction,LinearMap.coe_mk,AddHom.coe_mk,Matrix.cons_val]
  ring

/-- With ε equal to 1 or -1 these are the two open sign sets. Using
differences on the actual component also covers critical points of the
Gram parametrization. -/
def region (a b : Scalar) (B : Set Point) (ε : ℝ) :=
  {x | x ∈ B ∧ ∃ y ∈ arc a b B x, 0 < ε * disc (gram a b y - gram a b x)}

variable {ε : ℝ} {y : Point}

lemma gradient_cont (h : ContDiffAt ℝ 2 f x) : ContinuousAt (gradient f) x :=
  continuousAt_pi.mpr fun i => (partial_at_diff h i).continuousAt

lemma Chart.gram_cont (h : Chart B a b) (hx : x ∈ B) : ContinuousAt (gram a b) x := by
  have ha := gradient_cont (h.left _ hx)
  have hb := gradient_cont (h.right _ hx)
  have hmul {F G : Point → Point} (hF : ContinuousAt F x) (hG : ContinuousAt G x) :
      ContinuousAt (fun z => F z ⬝ᵥ G z) x := by
    have hc (i : Fin 3) := (continuousAt_pi.mp hF i).mul (continuousAt_pi.mp hG i)
    simp only [dot₃]
    exact ((hc 0).add (hc 1)).add (hc 2)
  apply continuousAt_pi.mpr
  intro i
  fin_cases i
  · exact hmul ha ha
  · exact hmul ha hb
  · exact hmul hb hb

theorem Chart.open_region (h : Chart B a b) (ε : ℝ) : IsOpen (region a b B ε) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨hx,y,hy,hne⟩
  obtain ⟨σ,hσ,hc,hs⟩ := h.transport hx hy
  have hm : ContinuousAt (fun z => gram a b (σ z) - gram a b z) x :=
    ((h.gram_cont (show σ x ∈ B by rw [hσ];exact (on_arc hy).1)).comp hc).sub (h.gram_cont hx)
  have hd : ContinuousAt (fun z => ε * disc (gram a b (σ z) - gram a b z)) x :=
    continuousAt_const.mul ((show Continuous disc by unfold disc;fun_prop).continuousAt.comp hm)
  have hn := (show ContinuousAt (fun _ : Point => (0 : ℝ)) x from continuousAt_const).eventually_lt
    hd (by simpa [hσ])
  filter_upwards [h.dom.mem_nhds hx,hs,hn] with z hz hz' hh
  exact ⟨hz,σ z,hz',hh⟩

/-- The sign of the determinant does not depend on a regular choice of
arc-basic labels. -/
theorem Chart.region_change (h : Chart B a b)
    (hf : ∀ y ∈ B, ContDiffAt ℝ 2 f y) (hg : ∀ y ∈ B, ContDiffAt ℝ 2 g y)
    (hF : basicOnArcs a b B f) (hG : basicOnArcs a b B g)
    (hp : p ∈ B) (hr : regular f g p) :
    p ∈ region a b B ε ↔ p ∈ region f g B ε := by
  obtain ⟨r,s,h₁⟩ := h.gradient_arc hf hF hp
  obtain ⟨t,v,h₂⟩ := h.gradient_arc hg hG hp
  have h₀ := mem_arc a b hp
  have hn := ((regular_transform (h₁ _ h₀) (h₂ _ h₀)).mp hr).1
  have hh (y) (hy : y ∈ arc a b B p) :
      0 < ε * disc (gram f g y - gram f g p) ↔ 0 < ε * disc (gram a b y - gram a b p) := by
    rw [gram_transform (h₁ y hy) (h₂ y hy),gram_transform (h₁ _ h₀) (h₂ _ h₀),
      ← map_sub,disc_transform,mul_left_comm]
    exact mul_pos_iff_of_pos_left (sq_pos_of_ne_zero hn)
  have he := (h.change hf hg hF hG hp hr).1
  simp only [region,mem_ofPred_eq,← he]
  constructor
  · rintro ⟨_,y,hy,ht⟩
    exact ⟨hp,y,hy,(hh _ hy).mpr ht⟩
  rintro ⟨_,y,hy,ht⟩
  exact ⟨hp,y,hy,(hh _ hy).mp ht⟩

end Snapshot
end Heat.Flows
