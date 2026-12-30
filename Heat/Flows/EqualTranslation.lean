module

public import Heat.Flows.EqualInfinite

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace EqualMetric
open Snapshot Heat.Helmholtz Heat.Helmholtz.Fiber Quadratic Thermal FiniteHeat

variable {B : Set Point} {I : Set ℝ} {a b f g F G : Scalar} {x y d w : Point}


open Fixed

lemma exists_radial (h : Data B a b) (hn : B.Nonempty) (k : Axis B a b d w) (hw : w ≠ 0) :
    ∃ x ∈ B, radius d w x ≠ 0 ∧ Fixed.direction a b x (radius d w x) := by
  have hp := dot_pos hw
  have h₀ : ∃ x ∈ B, radius d w x ≠ 0 := by
    by_contra! he
    obtain ⟨x,hx⟩ := hn
    have hz : rho d w =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [h.dom.mem_nhds hx] with z hz
      rw [rho,←radius_norm,he z hz,zero_dotProduct]
    have hh := lap_congr hz
    rw [rho_lap] at hh
    have hc : laplacian (fun _ => 0) x = 0 := by simp [laplacian,coordinate]
    rw [hc] at hh
    exact (by positivity : (0:ℝ) < 4*(w ⬝ᵥ w)^2).ne' hh
  obtain ⟨x,hx,hr⟩ := h₀
  refine ⟨x,hx,hr,?_⟩
  obtain ⟨_,_,he⟩ := h.toChart.fibre_gradient (fun z _ => (rho_ana d w z).contDiffAt)
    (rho_basic h k hw).2 x
  have ha : gradient (rho d w) x ⬝ᵥ radius d w x ≠ 0 := by
    rw [rho_grad,smul_dotProduct,smul_eq_mul]
    exact mul_ne_zero (by positivity) (dot_pos hr).ne'
  by_contra hh
  unfold Fixed.direction at hh
  push Not at hh
  exact ha (by rw [he x (self_mem_fibre hx _ _),add_dotProduct,smul_dotProduct,smul_dotProduct,
    hh.1,hh.2,smul_zero,smul_zero,add_zero])

lemma kills_labels (h : Data B a b) (H : Axis B a b d w) :
    Kills B d w a ∧ Kills B d w b := by
  have hh (y) (hy : y ∈ B) :
      motion d w y ⬝ᵥ gradient a y = 0 ∧ motion d w y ⬝ᵥ gradient b y = 0 := by
    obtain ⟨F,G,hF,hG,hr⟩ := h.labels y hy
    obtain ⟨r,v,hf⟩ := h.toChart.fibre_gradient (fun _ hz => (hF.spatial.1 _ hz).contDiffAt)
      hF.spatial.2 y
    obtain ⟨j,k,hg⟩ := h.toChart.fibre_gradient (fun _ hz => (hG.spatial.1 _ hz).contDiffAt)
      hG.spatial.2 y
    have h₁ := hf _ (self_mem_fibre hy _ _)
    have h₂ := hg _ (self_mem_fibre hy _ _)
    have hn := ((regular_transform h₁ h₂).mp hr).1
    have hu := H.kills F hF.spatial y hy
    have hv := H.kills G hG.spatial y hy
    rw [h₁,dotProduct_add,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul] at hu
    rw [h₂,dotProduct_add,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul] at hv
    constructor
    · apply mul_left_cancel₀ hn
      linear_combination k*hu-v*hv
    · apply mul_left_cancel₀ hn
      linear_combination r*hv-j*hu
  exact ⟨fun _ hy => (hh _ hy).1,fun _ hy => (hh _ hy).2⟩

/-- With finite rank in every physical direction, exact metric
identification leaves only a parallel line field. -/
theorem translation (h : Data B a b) (hn : B.Nonempty) (hi : IsOpen I) (ht : I.Nonempty)
    (hf : ∀ x ∈ B, ∀ r, Fixed.direction a b x r →
      FiniteDimensional ℝ (traces B (fibres a b) I x r)) :
    ∃ d : Point, d ≠ 0 ∧ Kills B d 0 a ∧ Kills B d 0 b := by
  obtain ⟨d,w,k⟩ := axis_exists h hn
  have hw : w = 0 := by
    by_contra hw
    obtain ⟨x,hx,hr,hd⟩ := exists_radial h hn k hw
    exact infinite h k hw hi ht hx (dot_pos hr).ne' (hf x hx _ hd)
  subst w
  obtain ⟨x,hx⟩ := hn
  exact ⟨d,by simpa [motion] using k.nonzero x hx,kills_labels h k⟩

end EqualMetric
end Heat.Flows
