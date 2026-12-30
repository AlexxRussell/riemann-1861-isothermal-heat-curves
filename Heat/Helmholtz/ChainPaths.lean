module

public import Heat.Helmholtz.ChainBalls

@[expose] public section

/-! Reachable Taylor expansions via finite chains of overlapping Euclidean balls. The rank at intermediate centres is unrestricted. -/

noncomputable section
namespace Heat.Helmholtz.Taylor
open Flows Real Matrix Set Filter MeasureTheory Cyl
open scoped Topology ContDiff

variable {o x y p : Point} {B U : Set Point} {μ ν σ R : ℝ}
  {P Q T S : Jets} {a b c f g : Scalar}

def Mode (x : Point) (P : Jets) (μ : ℝ) :=
  ∃ f, HasFPowerSeriesAt f P x ∧ ∀ᶠ y in 𝓝 x, laplacian f y = μ*f y

lemma Mode.realize (h : Mode x P μ) (hg : Growth P R) :
    EigenOn (ball x R) (extension x P) μ := by
  obtain ⟨f,hf,he⟩ := h
  exact (sufficient hf hg he).1

lemma Mode.series (h : Mode x P μ) : HasFPowerSeriesAt (extension x P) P x := by
  obtain ⟨f,hf,_⟩ := h
  exact hf.congr (extension_germ hf).symm

inductive Chain (U : Set Point) (o : Point) (P : Jets) : Point → Jets → Prop
  | start : Chain U o P o P
  | move {x y : Point} {R : ℝ} {S T : Jets} (prev : Chain U o P x S)
      (inside : ball x R ⊆ U) (step : y ∈ ball x R) (bound : Growth S R)
      (sum : HasFPowerSeriesAt (extension x S) T y) : Chain U o P y T

lemma Chain.inside (h : Chain U o P x S) (ho : o ∈ U) : x ∈ U := by
  cases h with
  | start => exact ho
  | move _ hs hy _ _ => exact hs hy

lemma Chain.mode (h : Chain U o P x S) (hm : Mode o P μ) : Mode x S μ := by
  induction h with
  | start => exact hm
  | move _ _ hy hb ht ih => exact ⟨_,ht,lap_germ (open_ball _ _) hy (ih.realize hb)⟩

lemma restrict (hf : EigenOn U f μ) (hi : B ⊆ U) : EigenOn B f μ :=
  ⟨hf.1.mono hi,fun _ hy => hf.2 _ (hi hy)⟩

lemma Chain.series (h : Chain U o P x S) (hf : EigenOn U f μ)
    (hp : HasFPowerSeriesAt f P o) : HasFPowerSeriesAt f S x := by
  induction h with
  | start => exact hp
  | move _ hs hy _ ht ih =>
    have he := unique_formula hy.1 ih (restrict hf hs) (EventuallyEq.refl _ _)
    exact ht.congr (he.eventuallyEq_of_mem ((open_ball _ _).mem_nhds hy)).symm

lemma Chain.back (h : Chain U o P x S) (hm : Mode o P μ) (hf : EigenOn U f μ)
    (he : f =ᶠ[𝓝 x] extension x S) : f =ᶠ[𝓝 o] extension o P := by
  induction h with
  | start => exact he
  | move hp hs hy hb ht ih =>
    have hg := (hp.mode hm).realize hb
    have hh := analytic_unique (open_ball _ _) (preconnected_ball _ _) hy
      (restrict hf hs) hg (he.trans (extension_germ ht))
    exact ih (hh.eventuallyEq_of_mem ((open_ball _ _).mem_nhds (mem_ball hy.1)))

end Heat.Helmholtz.Taylor
