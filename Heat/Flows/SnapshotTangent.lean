module

public import Heat.Flows.SnapshotSign

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Snapshot
open Heat.Helmholtz

variable {B U : Set Point} {I : Set ℝ} {a b f g c : Scalar} {p x : Point} {u : ℝ → Scalar}

/-- The signed tangent differentiates along a connected fibre even when
the functions differentiated have only one derivative at the base point. -/
theorem Chart.Z_congr (h : Chart B a b) (hp : p ∈ B) {F G : Point → Point}
    (hF : DifferentiableAt ℝ F p) (hG : DifferentiableAt ℝ G p)
    (he : ∀ y ∈ arc a b B p, F y = G y) : Z a b F p = Z a b G p := by
  obtain ⟨i,hi⟩ := regular_coordinate (h.reg _ hp)
  obtain ⟨γ,hγ,hd,hm⟩ := local_parameter h.dom hp (h.left _ hp) (h.right _ hp)
    (c := fun z => z i) (by fun_prop) hi
  have hd' := (hd.differentiableAt (by decide)).hasDerivAt
  let v := deriv γ (p i)
  have nz : v ≠ 0 := by
    have hid := (hasDerivAt_id' (p i)).congr_of_eventuallyEq
      (show (fun r => γ r i) =ᶠ[𝓝 (p i)] id from hm.mono fun _ ht => ht.2)
    have hv : v i = 1 := (hasDerivAt_pi.mp hd' i).unique hid
    intro hh
    rw [hh] at hv
    exact zero_ne_one hv
  have dot {w : Scalar} (hw : ContDiffAt ℝ 2 w p)
      (h₀ : ∀ z ∈ arc a b B p, w z = w p) : gradient w p ⬝ᵥ v = 0 := by
    have hw' : DifferentiableAt ℝ w (γ (p i)) := hγ.symm ▸ hw.differentiableAt (by decide)
    have hh := (hw'.hasFDerivAt.comp_hasDerivAt (p i) hd').unique
      ((hasDerivAt_const (p i) (w p)).congr_of_eventuallyEq
        (show w ∘ γ =ᶠ[𝓝 (p i)] fun _ => w p from hm.mono fun _ ht => h₀ _ ht.1))
    rw [hγ,derivative_dot (hw.differentiableAt (by decide))] at hh
    exact hh
  have hc : v ⨯₃ tangent a b p = 0 := by
    rw [tangent,← cross_anticomm,cross_cross_eq_smul_sub_smul,
      dot (h.left _ hp) (fun _ hy => (on_arc hy).2.1),
      dot (h.right _ hp) (fun _ hy => (on_arc hy).2.2)]
    simp
  obtain ⟨r,hr⟩ := parallel hc nz
  have h₁ : DifferentiableAt ℝ F (γ (p i)) := hγ.symm ▸ hF
  have h₂ : DifferentiableAt ℝ G (γ (p i)) := hγ.symm ▸ hG
  have hh := (h₁.hasFDerivAt.comp_hasDerivAt (p i) hd').unique
    ((h₂.hasFDerivAt.comp_hasDerivAt (p i) hd').congr_of_eventuallyEq
      (show F ∘ γ =ᶠ[𝓝 (p i)] G ∘ γ from hm.mono fun _ ht => he _ ht.1))
  rw [hγ] at hh
  unfold Z
  rw [hr,map_smul,map_smul]
  exact congrArg (r • ·) hh

lemma gram_differentiable (ha : ContDiffAt ℝ 2 a p) (hb : ContDiffAt ℝ 2 b p) :
    DifferentiableAt ℝ (gram a b) p := by
  have dot {f g : Scalar} (hf : ContDiffAt ℝ 2 f p) (hg : ContDiffAt ℝ 2 g p) :
      DifferentiableAt ℝ (fun z => gradient f z ⬝ᵥ gradient g z) p := by
    have hc (i : Fin 3) := (partial_at_diff hf i).mul (partial_at_diff hg i)
    simp only [dot₃]
    exact ((hc 0).add (hc 1)).add (hc 2)
  apply differentiableAt_pi.mpr
  intro i
  fin_cases i
  · exact dot ha ha
  · exact dot ha hb
  · exact dot hb hb


/-- The transformation formula uses only C² labels. The derivative is
tangential, so no derivatives of the transition coefficients occur. -/
theorem Chart.first_change (h : Chart B a b) (hp : p ∈ B)
    (hf : ContDiffAt ℝ 2 f p) (hg : ContDiffAt ℝ 2 g p) {r s t v : ℝ}
    (h₁ : ∀ y ∈ arc a b B p, gradient f y = r • gradient a y + s • gradient b y)
    (h₂ : ∀ y ∈ arc a b B p, gradient g y = t • gradient a y + v • gradient b y) :
    first f g p = (r*v-s*t) • gramAction r s t v (first a b p) := by
  let L := (gramAction r s t v).toContinuousLinearMap
  have hd := gram_differentiable (h.left _ hp) (h.right _ hp)
  have he := L.hasFDerivAt.comp p hd.hasFDerivAt
  have hc := h.Z_congr hp (gram_differentiable hf hg) he.differentiableAt
    (fun y hy => gram_transform (h₁ _ hy) (h₂ _ hy))
  have ht : tangent f g p = (r*v-s*t) • tangent a b p := by
    rw [tangent,tangent,h₁ _ (mem_arc _ _ hp),h₂ _ (mem_arc _ _ hp),cross_change]
  unfold first Z at *
  rw [ht,map_smul,hc,he.fderiv]
  rfl

def jetDisc (a b : Scalar) (x : Point) := disc (first a b x)

theorem Chart.disc_change (h : Chart B a b)
    (hf : ∀ y ∈ B, ContDiffAt ℝ 2 f y) (hg : ∀ y ∈ B, ContDiffAt ℝ 2 g y)
    (hF : basicOnArcs a b B f) (hG : basicOnArcs a b B g)
    (hp : p ∈ B) (hr : regular f g p) :
    ∃ r s t v : ℝ, r*v-s*t ≠ 0 ∧
      gradient f p = r • gradient a p + s • gradient b p ∧
      gradient g p = t • gradient a p + v • gradient b p ∧
      first f g p = (r*v-s*t) • gramAction r s t v (first a b p) ∧
      jetDisc f g p = (r*v-s*t)^4 * jetDisc a b p := by
  obtain ⟨r,s,h₁⟩ := h.gradient_arc hf hF hp
  obtain ⟨t,v,h₂⟩ := h.gradient_arc hg hG hp
  have h₀ := mem_arc a b hp
  have hn := ((regular_transform (h₁ _ h₀) (h₂ _ h₀)).mp hr).1
  have he := h.first_change hp (hf _ hp) (hg _ hp) h₁ h₂
  refine ⟨r,s,t,v,hn,h₁ _ h₀,h₂ _ h₀,he,?_⟩
  unfold jetDisc
  rw [he,disc_smul,disc_transform]
  ring

lemma jetDisc_analytic (hf : AnalyticOnNhd ℝ f B) (hg : AnalyticOnNhd ℝ g B) :
    AnalyticOnNhd ℝ (jetDisc f g) B := by
  intro x hx
  have hd := anaCoord (anaFirst (hf _ hx) (hg _ hx))
  exact ((hd 0).mul (hd 2)).sub ((hd 1).pow 2)

end Snapshot
end Heat.Flows
