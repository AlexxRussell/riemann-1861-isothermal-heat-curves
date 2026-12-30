module

public import Heat.Helmholtz.EnvelopeClassification
public import Heat.Helmholtz.EnvelopeScalar
public import Heat.Weighted.Calculus

@[expose] public section

/-! The parallel coefficient is unique on the full domain.  On every
connected open region of regularity of the scalar label, even with
disconnected levels, a single analytic profile suffices. -/

noncomputable section
namespace Heat.Helmholtz.Fiber
open Flows Real Matrix Set Filter
open scoped Topology ContDiff

namespace Envelope

variable {p : Labels} {x : Point} {T F : Labels → ℝ}

open Bivariate Snapshot

variable {B : Set Point} {I : Set ℝ} {a b w f g : Scalar} {u : ℝ → Scalar} {t s : ℝ}
    {N : Labels → Point} {A : Labels → ℝ}


variable {c d : ℝ}

def shear (f g : Scalar) (c : ℝ) : Scalar := fun y => f y + c*g y

lemma shear_ana (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g x) (c : ℝ) :
    AnalyticAt ℝ (shear f g c) x := hf.add (analyticAt_const.mul hg)

lemma shear_grad (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g x) (c : ℝ) :
    gradient (shear f g c) x = gradient f x + c • gradient g x := by
  have he : (fun y => (1:ℝ)*f y+c*g y+0) = shear f g c := by ext; simp [shear]
  simpa only [he,one_smul] using
    grad_affine hf.differentiableAt hg.differentiableAt 1 c 0

def Coefficient (B : Set Point) (f g w : Scalar) (c d : ℝ) :=
  ∀ y ∈ B, tangent (shear f g c) (shear w g (-d)) y = 0

lemma coefficient_unique {e : ℝ} (hx : x ∈ B)
    (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g x) (hw : AnalyticAt ℝ w x)
    (hr : regular f g x) (hd : Coefficient B f g w c d) (he : Coefficient B f g w c e) :
    d = e := by
  have hh : tangent (shear f g c) (shear w g (-d)) x =
      tangent (shear f g c) (shear w g (-e)) x := by rw [hd x hx,he x hx]
  rw [tangent,tangent,shear_grad hf hg,shear_grad hw hg,shear_grad hw hg] at hh
  simp only [map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,cross_self,smul_zero,
    add_zero] at hh
  have he' := add_left_cancel hh
  apply neg_injective
  apply smul_left_injective ℝ hr
  exact he'

lemma local_coefficient (ho : IsOpen B) (hc : IsPreconnected B) (hx : x ∈ B)
    (hf : AnalyticOnNhd ℝ f B) (hg : AnalyticOnNhd ℝ g B) (hw : AnalyticOnNhd ℝ w B)
    (h : ∃ G : ℝ → ℝ, AnalyticAt ℝ G (shear f g c x) ∧
      shear w g (-d) =ᶠ[𝓝 x] G ∘ shear f g c) :
    Coefficient B f g w c d := by
  obtain ⟨G,hG,he⟩ := h
  have ha : AnalyticOnNhd ℝ (shear f g c) B := fun y hy => shear_ana (hf y hy) (hg y hy) c
  have hb : AnalyticOnNhd ℝ (shear w g (-d)) B := fun y hy => shear_ana (hw y hy) (hg y hy) _
  have ht : AnalyticOnNhd ℝ (tangent (shear f g c) (shear w g (-d))) B :=
    fun y hy => anaTangent (ha y hy) (hb y hy)
  have hh : tangent (shear f g c) (shear w g (-d)) =ᶠ[𝓝 x] 0 := by
    filter_upwards [ho.mem_nhds hx,(ha x hx).continuousAt.eventually hG.eventually_analyticAt,
      eventually_eventually_nhds.mpr he] with y hy hy' he'
    rw [tangent,grad_congr (a:=shear w g (-d)) (b:=G ∘ shear f g c) he',
      Weighted.grad_scalar (ha y hy).differentiableAt hy'.differentiableAt,
      map_smul,cross_self,smul_zero]
    rfl
  exact fun _ hy => ht.eqOn_zero_of_preconnected_of_eventuallyEq_zero hc hx hh hy

def GlobalParallel (B : Set Point) (a b f g : Scalar) (c : ℝ) :=
  ∀ w, Space B a b w → ∃! d, Coefficient B f g w c d ∧
    ∀ U : Set Point, IsOpen U → IsPreconnected U → U ⊆ B →
      (∀ y ∈ U, gradient (shear f g c) y ≠ 0) →
      ∃ G : ℝ → ℝ, AnalyticOnNhd ℝ G (shear f g c '' U) ∧
        ∀ y ∈ U, w y = d*g y + G (shear f g c y)

theorem global_parallel (h : System B I a b u) (ht : t ∈ I) (hs : s ∈ I)
    (hx : x ∈ B) (hp : ParallelAt B a b (u t) (u s) c x) :
    GlobalParallel B a b (u t) (u s) c := by
  have hf := h.analytic _ ht
  have hg := h.analytic _ hs
  intro w hw
  obtain ⟨F,_,he,d,G,hG,he'⟩ := hp.2 w hw
  have hd : Coefficient B (u t) (u s) w c d := by
    apply local_coefficient h.dom h.conn hx hf hg hw.1
    refine ⟨G,hG,?_⟩
    filter_upwards [he,(pair_continuous (hf _ hx).continuousAt (hg _ hx).continuousAt).eventually
      he'] with y hy hy'
    have h₀ : w y = d*u s y + G (shear (u t) (u s) c y) := hy.trans hy'
    change w y + (-d)*u s y = G (shear (u t) (u s) c y)
    rw [h₀]
    ring
  refine ⟨d,⟨hd,?_⟩,fun e hm =>
    coefficient_unique hx (hf _ hx) (hg _ hx) (hw.1 _ hx) hp.1 hm.1 hd⟩
  intro U ho hc hu hn
  have ha := fun y hy => shear_ana (hf y (hu hy)) (hg y (hu hy)) c
  have hb := fun y hy => shear_ana (hw.1 y (hu hy)) (hg y (hu hy)) (-d)
  obtain ⟨F,hF,hF'⟩ := factor_scalar ho hc ha hn hb (fun _ hy => hd _ (hu hy))
  refine ⟨F,hF,fun y hy => ?_⟩
  rw [← hF' y hy,shear]
  ring

end Envelope

end Heat.Helmholtz.Fiber
