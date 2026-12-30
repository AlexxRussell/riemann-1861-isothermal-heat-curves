module

public import Heat.Flows.CircularComplete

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

namespace Oblique
variable {α β γ δ ρ σ τ : ℝ} {θ : Scalar}
  {P Q T G H : ℝ → ℝ}

def verticalSq (b : Scalar) (x : Point) := coordinate 2 b x ^ 2

def angularSq (b : Scalar) (x : Point) := r x ^ 2 * (width b x - verticalSq b x)

lemma speeds (hx : 0 < r x) (b : Scalar) :
    width b x = angularSq b x / r x^2 + verticalSq b x := by
  rw [angularSq,mul_div_cancel_left₀ _ (pow_ne_zero 2 hx.ne'),sub_add_cancel]

lemma speeds_move (hk : 0 < k) (hf : AnalyticAt ℝ b (move k x)) (he : b =ᶠ[𝓝 x] b ∘ move k) :
    verticalSq b x = verticalSq b (move k x) ∧ angularSq b x = angularSq b (move k x) := by
  have hh (i : Fin 3) : coordinate i b x = weights k i * coordinate i b (move k x) :=
    (coord_congr he i).trans (move_coord i hf)
  constructor
  · simp only [verticalSq,hh 2,weights,cons_val,one_mul]
  simp only [angularSq,width,verticalSq,dot₃,gradient,scaled hk]
  rw [hh 0,hh 1,hh 2]
  simp only [weights,cons_val]
  ring

structure Drift (B : Set Point) (b : Scalar) (C D : Labels → ℝ) : Prop extends Patch B b where
  speedAnalytic : AnalyticOnNhd ℝ C (pair r b '' B)
  restAnalytic : AnalyticOnNhd ℝ D (pair r b '' B)
  law : ∀ y ∈ B, laplacian b y = D (pair r b y) + C (pair r b y) * width b y

lemma Drift.transport (h : Drift B b C D) (_hx : x ∈ B)
    (hk : 0 < k) (hm : move k x ∈ B) (he : b =ᶠ[𝓝 x] b ∘ move k) :
    circle b x + r (move k x)^2 * axial b x =
      C ![r (move k x),b x] * (angularSq b x + r (move k x)^2 * verticalSq b x) +
      r (move k x)^2 * D ![r (move k x),b x] := by
  obtain ⟨hb,ha,hc⟩ := invariant hk (h.second _ hm) he
  obtain ⟨hv,ht⟩ := speeds_move hk (h.second _ hm) he
  rw [hb,ha,hc,hv,ht]
  have hh := h.law _ hm
  unfold pair at hh
  unfold circle axial angularSq
  linear_combination r (move k x)^2 * hh

lemma Drift.slices (h : Drift B b C D) (hx : x ∈ B) :
    ∀ᶠ s in 𝓝 (r x), ∀ᶠ y in 𝓝 x, circle b y + s^2 * axial b y =
      C ![s,b y] * (angularSq b y + s^2 * verticalSq b y) + s^2 * D ![s,b y] := by
  obtain ⟨J,ho,h₁,hp,U,hu,h₂,hs,hh⟩ := h.orbit hx
  have hr := h.positive _ hx
  have ht : ContinuousAt (fun s : ℝ => s / r x) (r x) := continuousAt_id.div_const _
  have hm : r x/r x ∈ J := by rwa [div_self hr.ne']
  filter_upwards [ht.eventually (ho.eventually_mem hm)] with s hj
  have hd : ContinuousAt (fun y => s / r y) x :=
    continuousAt_const.div (h.first _ hx).continuousAt hr.ne'
  filter_upwards [hu.mem_nhds h₂,hd.eventually (ho.eventually_mem hj)] with y hy hk
  have he : b =ᶠ[𝓝 y] b ∘ move (s/r y) :=
    (hu.eventually_mem hy).mono fun _ hz => (hh _ hk _ hz).2.1
  have hq : r (move (s/r y) y) = s :=
    (scaled (hp hk) y).trans (div_mul_cancel₀ _ (h.positive _ (hs hy)).ne')
  simpa only [hq] using h.transport (hs hy) (hp hk) (hh _ hk y hy).1 he

end Oblique
end Circular
end Transnormal
end Heat.Flows
