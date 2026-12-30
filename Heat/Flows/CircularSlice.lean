module

public import Heat.Flows.CircularLevels

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Transnormal
open Quadratic Thermal Bivariate Split FiniteHeat Heat.Helmholtz
open scoped ContDiff

variable {B U : Set Point} {a b f : Scalar} {x : Point} {I J : Set ℝ} {u : ℝ → Scalar}
    {E : Point → Point → Prop} {A : Labels → Point} {W : Labels → Labels}
    {p : Labels} {F : Labels → ℝ} {t s : ℝ} {L M : ℝ → ℝ → ℝ}

namespace Circular
open Heat.Weighted Surface
variable {k l : ℝ} {C D : Labels → ℝ} {c d : ℝ → ℝ} {y : Point}

lemma Patch.range (h : Patch B b) (hx : x ∈ B) :
    r '' B ∈ 𝓝 (r x) := by
  have hp : 0 < r x := h.positive _ hx
  have hc : ContinuousAt (fun s : ℝ => move (s / r x) x) (r x) :=
    ((derivative x (r x / r x)).continuousAt.comp
      (f := fun s : ℝ => s/r x) (continuousAt_id.div_const (r x)))
  have hv : move (r x / r x) x ∈ B := by rwa [div_self hp.ne',at_one]
  filter_upwards [hc.eventually (h.dom.eventually_mem hv),Ioi_mem_nhds hp] with s hs ht
  exact ⟨_,hs,by rw [scaled (div_pos ht hp),div_mul_cancel₀ _ hp.ne']⟩

lemma Patch.at_level (h : Patch B b) (hl : Circular.levels B b) (hx : x ∈ B) :
    ∀ᶠ s in 𝓝 (r x), ∃ m n : ℝ, ∀ᶠ y in 𝓝 x,
      circle b y / s^2 + axial b y = m*b y + n := by
  obtain ⟨J,ho,h₁,hp,U,hu,h₂,hs,hh⟩ := h.orbit hx
  have hr := h.positive _ hx
  have ht : ContinuousAt (fun s : ℝ => s / r x) (r x) := continuousAt_id.div_const _
  have hm : r x/r x ∈ J := by rwa [div_self hr.ne']
  filter_upwards [h.range hx,ht.eventually (ho.eventually_mem hm)] with s hsb hj
  obtain ⟨m,n,he⟩ := hl _ hsb
  refine ⟨m,n,?_⟩
  have hd : ContinuousAt (fun y => s / r y) x :=
    continuousAt_const.div (h.first _ hx).continuousAt hr.ne'
  filter_upwards [hu.mem_nhds h₂,hd.eventually (ho.eventually_mem hj)] with y hy hk
  obtain ⟨hb,hb',ha,hc⟩ := hh _ hk _ hy
  have hq : r (move (s/r y) y) = s :=
    (scaled (hp hk) y).trans (div_mul_cancel₀ _ (h.positive _ (hs hy)).ne')
  have hz := he _ hb hq
  rwa [lap (h.positive _ hb),hq,← hc,← ha,← hb'] at hz

end Circular
end Transnormal
end Heat.Flows
