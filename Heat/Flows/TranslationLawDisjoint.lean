module

public import Heat.Flows.TranslationLawClassification
public import Heat.Flows.TranslationLawDeterminant

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace TranslationODE
open Heat.Helmholtz Transnormal.Translation Transnormal.RadialModes
open Quadratic Bivariate FiniteHeat
open scoped ContDiff

variable {B U D : Set Point} {p x y : Point} {ρ : ℝ} {a b f g r s : Scalar}
  {I : Set ℝ} {u v : ℝ → Scalar} {E : Point → Point → Prop} {R : Motion}

variable {P : Model} {k d l : ℝ} {ζ F : ℂ → ℂ} {C : ℂ}

def sample (u : ℝ → Scalar) (x : Point) :=
  TranslationODE.determinant (fun t => u t x)

lemma ThirdGeometry.sample_zero (h : ThirdGeometry B a b) (ho : IsOpen B) (hc : IsConnected B)
    (hu : solves B (fibres a b) univ u) (hx : x ∈ B) : sample u x = 0 := by
  obtain ⟨R,k,l,C,F,ζ,hF,_,hh⟩ := h.complete ho hc
  obtain ⟨w,hw,_⟩ := ((hh univ isOpen_univ isConnected_univ _ Six.Pencil.Fits.full).2.2 u).mp hu
  let r := Conformal.level ζ (R.rev.act x)
  let s := Conformal.label C k ζ (R.rev.act x)
  have he : (fun t => u t x) = (fun t : ℝ =>
      w 0+w 1*r+s*w 2+(w 3*s*exp (-2*k*r))*exp (4*k^2*t)) := by
    funext t
    rw [hw t (mem_univ _) hx,field,Function.comp_apply,third_solution]
    unfold r s
    ring
  rw [sample,he]
  exact pure _ _ _

lemma nonzero_first (h : Chart P B f g) (hn : B.Nonempty) : ∃ y ∈ B, f y ≠ 0 := by
  by_contra! hh
  obtain ⟨x,hx⟩ := hn
  have he : f =ᶠ[𝓝 x] fun _ => 0 := (h.dom.eventually_mem hx).mono hh
  have hg : gradient f x = 0 := by
    rw [grad_congr he]
    funext i
    simp [gradient,coordinate]
  apply h.reg x hx
  rw [hg,map_zero,LinearMap.zero_apply]

lemma FourthGeometry.sample_negative (h : FourthGeometry B a b) (ho : IsOpen B)
    (hc : IsConnected B) : ∃ u, solves B (fibres a b) univ u ∧ ∃ x ∈ B, sample u x < 0 := by
  obtain ⟨R,k,θ,hk,hθ,_,hh⟩ := h.complete ho hc
  obtain ⟨x,hx,hq⟩ := nonzero_first (Helix.chart hθ hk) (Presentation.connected R hc).nonempty
  let w : Coeff 4 := ![0,0,0,1]
  let u := field R (fourth (k^2)) (Helix.scaled k θ) (Helix.level k) w
  refine ⟨u,(hh univ isOpen_univ isConnected_univ _ Six.Pencil.Fits.full).2.1 w,R.act x,hx,?_⟩
  let q := Helix.scaled k θ x
  let r := Helix.level k x
  have he : (fun t => u t (R.act x)) = (fun t : ℝ =>
      (q*r+(-2*k^2*q)*t)*exp (k^2*t)) := by
    funext t
    unfold u q r
    rw [field,Function.comp_apply,R.rev_act,fourth_solution]
    simp only [w,cons_val]
    ring
  rw [sample,he]
  exact jordan _ _ _ (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hk)) hq)
    (pow_ne_zero _ hk)

/-- A single heat observable distinguishes the two geometries, without
any restriction on the relabelling or relative spatial orientation. -/
theorem disjoint (ho : IsOpen B) (hc : IsConnected B)
    (ht : ThirdGeometry B a b) (hf : FourthGeometry B a b) : False := by
  obtain ⟨u,hu,x,hx,hn⟩ := hf.sample_negative ho hc
  exact hn.ne (ht.sample_zero ho hc hu hx)

end TranslationODE
end Heat.Flows
