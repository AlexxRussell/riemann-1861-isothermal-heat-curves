module

public import Heat.Helmholtz.RecoveryLocal

@[expose] public section

/-! For fixed ordered eigenvalues, 84 scalar coordinates determine the global triple whenever the third-order symbol is injective. -/

noncomputable section
namespace Heat.Helmholtz.Recovery
open Flows Real Matrix Set Filter
open scoped Topology ContDiff

open Null (germs diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm
  zero_iff eq_iff)
open Line (evaluate evaluate_at grad grad_at pack cross_pack dot_pack vanish zero_jet diff_zero
  diff_sum grad_sub lap_diff)
open Umbilic (Vec walk walk_zero walk_add walk_sub walk_mul walk_const grad_mul grad_add
  H H_symm speed)

open Fiber (Ordinary NormalizedLine Submersion profileData FlowEquation)

variable {p : Point} {a b c d e f : Scalar} {C D P Q : Labels → Point}
  {W : Labels → Labels} {F G : Labels → ℝ} {μ ν σ : ℝ} {z : Labels}

inductive ChartType
  | direct
  | swapped
  | sheared

namespace ChartType

def law : ChartType → ℝ → ℝ → Law
  | direct,μ,ν => diag μ ν
  | swapped,μ,ν => diag ν μ
  | sheared,μ,ν => shear μ ν

def left : ChartType → Scalar → Scalar → Scalar
  | direct,a,_ | sheared,a,_ => a
  | swapped,_,b => b

def right : ChartType → Scalar → Scalar → Scalar
  | direct,_,b => b
  | swapped,a,_ => a
  | sheared,a,b => a+b

lemma invert (k : ChartType) (ha : k.left d e =ᶠ[𝓝 p] k.left a b)
    (hb : k.right d e =ᶠ[𝓝 p] k.right a b) : d =ᶠ[𝓝 p] a ∧ e =ᶠ[𝓝 p] b := by
  cases k with
  | direct => exact ⟨ha,hb⟩
  | swapped => exact ⟨hb,ha⟩
  | sheared =>
    refine ⟨ha,?_⟩
    filter_upwards [ha,hb] with x hx hy
    change d x = a x at hx
    change d x + e x = a x + b x at hy
    exact add_left_cancel (hx ▸ hy : a x + e x = a x + b x)

end ChartType

abbrev Cover (k : ChartType) (a b c : Scalar) (μ ν σ : ℝ) (p : Point) :=
  Patch (k.law μ ν) (k.left a b) (k.right a b) c σ p

variable {B : Set Point} {k : ChartType}

theorem atlas (h : Triple B a b c μ ν σ) (ho : IsOpen B) (hc : IsPreconnected B)
    (hr : pairRank B a b = 2) :
    Generic B fun p => ∃ k, Nonempty (Cover k a b c μ ν σ p) := by
  apply (Fiber.generic_atlas h ho hc hr).imp
  intro p _ hp
  rcases hp with h'|h'|h'
  · refine ⟨.direct,patch_iff.mpr ?_⟩
    rw [ChartType.law,diag_flow]
    exact h'
  · refine ⟨.swapped,patch_iff.mpr ?_⟩
    rw [ChartType.law,diag_flow]
    exact h'
  refine ⟨.sheared,patch_iff.mpr ?_⟩
  rw [ChartType.law,shear_flow]
  exact h'

theorem global_of_raises (h : Triple B a b c μ ν σ) (h' : Triple B d e f μ ν σ)
    (ho : IsOpen B) (hc : IsPreconnected B) (hp : p ∈ B)
    (H : Cover k a b c μ ν σ p) (K : Cover k d e f μ ν σ p)
    (hi : Raises H.model K.model) (he : K.data = H.data) :
    EqOn d a B ∧ EqOn e b B ∧ EqOn f c B := by
  obtain ⟨hl,hr,hf⟩ := germ (H:=H) (K:=K) hi he
  obtain ⟨ha,hb⟩ := k.invert hl hr
  have hx (w z : Scalar) (μ : ℝ) (hw : EigenOn B w μ) (hz : EigenOn B z μ)
      (hh : w =ᶠ[𝓝 p] z) : EqOn w z B :=
    (Reg.eigen_analytic ho hw).eqOn_of_preconnected_of_eventuallyEq
      (Reg.eigen_analytic ho hz) hc hp hh
  exact ⟨hx _ _ _ h'.first h.first ha,hx _ _ _ h'.second h.second hb,
    hx _ _ _ h'.third h.third hf⟩

theorem global_unique (h : Triple B a b c μ ν σ) (h' : Triple B d e f μ ν σ)
    (ho : IsOpen B) (hc : IsPreconnected B) (hp : p ∈ B)
    (H : Cover k a b c μ ν σ p) (K : Cover k d e f μ ν σ p)
    (hi : Injective H.model) (he : K.data = H.data) :
    EqOn d a B ∧ EqOn e b B ∧ EqOn f c B :=
  global_of_raises h h' ho hc hp H K (hi.raises H.system K.system) he

end Heat.Helmholtz.Recovery
