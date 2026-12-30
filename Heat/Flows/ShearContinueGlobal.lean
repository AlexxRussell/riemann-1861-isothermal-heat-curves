module

public import Heat.Flows.ShearContinueUnique

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Moving
variable {K : Type*} [Field K]
open Speed

namespace Spatial
open Heat.Helmholtz FiniteHeat
open Heat.Helmholtz.Null (germ germ_eq germ_ne germ_zero germ_add germ_mul Frac)
variable {o : Point} {r s f g q c : Scalar} {B U : Set Point} {I : Set ℝ} {u : ℝ → Scalar}

open Transnormal Quadratic
variable {A : Labels → Point} {W V : Labels → Labels} {v : Point}
  {a b : ℝ → ℝ} {x y p : Point} {ρ : ℝ}

namespace Directed
variable {F G : ℝ → ℝ} {J : Set ℝ} {t k d l : ℝ}

variable (h : Directed B r s A W V a b)
include h

lemma global_third_label (hc : IsPreconnected B) (hu : IsOpen U) (huc : IsPreconnected U)
    (hs : U ⊆ B) (hx : x ∈ U)
    (H : Clock a F (r '' U)) (he : ∀ y ∈ U, laplacian (F ∘ r) y = 0) :
    ∃ G : ℝ → ℝ, Parameter G (r '' B) ∧ EqOn G F (r '' U) ∧
      ∀ t ∈ r '' B, deriv G t * a t = 1 := by
  have ht : r x ∈ r '' U := mem_image_of_mem r hx
  have htB : r x ∈ r '' B := mem_image_of_mem r (hs hx)
  obtain ⟨hJ,hJc⟩ := interval h.dom hc h.first (fun _ => h.first_ne)
  obtain ⟨hU,hUc⟩ := interval hu huc (h.first.mono hs) (fun _ hy => h.first_ne (hs hy))
  obtain ⟨C,hC,hl⟩ := h.law_of_lap (k := 0) hc hu hs hx H
    (fun y hy => by rw [he y hy,zero_mul])
  have ha : a (r x) ≠ 0 := fun hz => one_ne_zero
    ((H.velocity _ ht).symm.trans (by rw [hz,mul_zero]))
  obtain ⟨G,hG,hmatch,heq⟩ := normalize hJ hJc h.left hC hl htB ha (by simp : (1:ℝ) - 0 * F (r x) ≠ 0)
  have hsub : r '' U ⊆ r '' B := image_mono hs
  have hD : ∀ t ∈ r '' U, deriv F t * a t + 0 * F t = 1 :=
    fun t ht' => by rw [zero_mul,add_zero]; exact H.velocity t ht'
  have hG' : ∀ t ∈ r '' U, deriv G t * a t + 0 * G t = 1 :=
    fun t ht' => heq t (hsub ht')
  refine ⟨G,hG,?_,fun t ht' => by simpa using heq t ht'⟩
  exact unique hU hUc H (hG.analytic.mono hsub) H.analytic hG' hD ht hmatch

lemma global_fourth_label (hc : IsPreconnected B) (hu : IsOpen U) (huc : IsPreconnected U)
    (hs : U ⊆ B) (hx : x ∈ U)
    (H : Clock a F (r '' U)) (hk : k ≠ 0) (hl₀ : l ≠ 0)
    (he : ∀ y ∈ U, laplacian (F ∘ r) y = k * (speed (F ∘ r) y - 1)) :
    ∃ G : ℝ → ℝ, Parameter G (r '' B) ∧
      EqOn G (fun t => l * exp (-k * F t)) (r '' U) ∧
      ∀ t ∈ r '' B, deriv G t * a t + k * G t = 0 := by
  have ht : r x ∈ r '' U := mem_image_of_mem r hx
  have htB : r x ∈ r '' B := mem_image_of_mem r (hs hx)
  obtain ⟨hJ,hJc⟩ := interval h.dom hc h.first (fun _ => h.first_ne)
  obtain ⟨hU_open,hUc⟩ := interval hu huc (h.first.mono hs) (fun _ hy => h.first_ne (hs hy))
  obtain ⟨C,hC,hl⟩ := h.law_of_lap hc hu hs hx H he
  have ha : a (r x) ≠ 0 := fun hz => one_ne_zero
    ((H.velocity _ ht).symm.trans (by rw [hz,mul_zero]))
  let D : ℝ → ℝ := fun t => l * exp (-k * F t)
  have hm : (0 : ℝ) - k * D (r x) ≠ 0 := by
    simp only [zero_sub,neg_ne_zero,D]
    exact mul_ne_zero hk (mul_ne_zero hl₀ (exp_pos _).ne')
  obtain ⟨G,hG,hmatch,heq⟩ := normalize hJ hJc h.left hC hl htB ha hm
  have hsub : r '' U ⊆ r '' B := image_mono hs
  have hD_ana : AnalyticOnNhd ℝ D (r '' U) :=
    fun t ht' => analyticAt_const.mul ((analyticAt_const.mul (H.analytic t ht')).rexp)
  have hD_eq : ∀ t ∈ r '' U, deriv D t * a t + k * D t = 0 := by
    intro t ht'
    have hd : deriv D t = l * (exp (-k * F t) * (-k * deriv F t)) :=
      (((H.analytic t ht').differentiableAt.hasDerivAt.const_mul (-k)).exp.const_mul l).deriv
    rw [hd]
    unfold D
    linear_combination -k * l * exp (-k * F t) * H.velocity t ht'
  refine ⟨G,hG,?_,heq⟩
  exact unique hU_open hUc H (hG.analytic.mono hsub) hD_ana
    (fun t ht' => heq t (hsub ht')) hD_eq ht hmatch

open TranslationODE.Spatial

lemma local_form_same (hu : Snapshot.System B I r s u) (hi : IsPreconnected I) :
    ∃ x ρ F, 0 < ρ ∧ ball x ρ ⊆ B ∧ Clock a F (r '' ball x ρ) ∧
      Adapted (ball x ρ) (F ∘ r) (logarithm (F ∘ r)) ∧
      TranslationODE.Same (ball x ρ) r s (F ∘ r) (logarithm (F ∘ r)) ∧
      ((∃ k d, k ≠ 0 ∧ Third (ball x ρ) (F ∘ r) (logarithm (F ∘ r)) k d) ∨
        ∃ k, k ≠ 0 ∧ Fourth (ball x ρ) (F ∘ r) (logarithm (F ∘ r)) k) := by
  obtain ⟨p,δ,_,hs,h₀,ha,hb⟩ := h.active_ball
  have hc := Circular.Oblique.system_subset hu (open_ball _ _) (preconnected_ball _ _) hs
  obtain ⟨F,G,H,L⟩ := h₀.clocks hc.conn ha hb
  have hax := h₀.axial H L
  have hsys := (same H L).system (h₀.chart H L) hc
  obtain ⟨x,ρ,hρ,ht,hg⟩ := hax.patch hsys.conn (h₀.varying H)
  have hs' := Circular.Oblique.system_subset hsys (open_ball _ _) (preconnected_ball _ _) ht
  obtain ⟨h₁,h₂⟩ := (hax.restrict ht (open_ball _ _)).adapted hs'.conn hg
  have hsys' := h₂.system h₁.chart hs'
  refine ⟨x,ρ,F,hρ,ht.trans hs,H.restrict (image_mono ht),h₁,
    ((same H L).restrict ht).trans h₂,h₁.alternatives hsys' hi (mem_ball hρ)⟩

end Directed
end Spatial
end Moving
end Heat.Flows
