module

public import Heat.Flows.SplitMixedJet
public import Heat.Flows.SplitMixed

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Split
open Quadratic Thermal Bivariate
open scoped ContDiff

variable {U : Set Labels} {I : Set ℝ} {F G : Profile} {f g : Labels → ℝ}
    {z : Labels} {i j : Fin 2} {t r : ℝ} {J : Set ℝ} {W V : ℝ → ℝ → ℝ}

variable {a b : ℝ → ℝ} {c d k s : ℝ}


def errorTerm (a : ℝ → ℝ) (c : ℝ) (W : ℝ → ℝ → ℝ) (t x : ℝ) :=
  time W t x - L a c (W t) x

lemma error_smooth (a : ℝ → ℝ) (c : ℝ) (hw : Good J I W)
    (ho : IsOpen J) (hi : IsOpen I) (ht : t ∈ I) (hr : r ∈ J) :
    ContDiffAt ℝ ∞ (fun t => errorTerm a c W t r) t := by
  have hd := hw.dx ho hi
  exact (hw.dt ht hr).sub
    ((contDiffAt_const.mul ((hd.dx ho hi).time ht hr)).add (contDiffAt_const.mul (hd.time ht hr)))

lemma plus_constant {w : ℝ → ℝ} (a : ℝ → ℝ) (c d : ℝ) (hw : AnalyticAt ℝ w r) :
    L a c (fun x => w x + d) r = L a c w r := by
  have he : deriv (fun x => w x+d) =ᶠ[𝓝 r] deriv w := by
    filter_upwards [hw.eventually_analyticAt] with y hy
    exact (hy.differentiableAt.hasDerivAt.add_const _).deriv
  rw [L,L,he.deriv_eq,he.self_of_nhds]

def shift (W : ℝ → ℝ → ℝ) (g : ℝ → ℝ) (t x : ℝ) := W t x + g t

lemma shift_solve {q : ℝ → ℝ} (hw : Good J I W) (hq : ∀ t ∈ I, ContDiffAt ℝ ∞ q t)
    (he : ∀ t ∈ I, ∀ x ∈ J, errorTerm a c W t x = -deriv q t) :
    HeatOn J I a c (shift W q) := by
  refine ⟨hw.add (Good.temporal hq),?_⟩
  intro t ht x hx
  have hd : time (shift W q) t x = time W t x + deriv q t :=
    ((hw.has_time ht hx).add ((hq t ht).differentiableAt (by simp)).hasDerivAt).deriv
  rw [hd]
  unfold shift
  rw [plus_constant _ _ _ (hw.spatial t ht x hx)]
  have ha := he t ht x hx
  unfold errorTerm at ha
  linarith

theorem mixed_equations (hw : Good (proj 0 U) I W) (hv : Good (proj 1 U) I V) :
    Equations U I c d cross (diagonals a b) (mixed W V) ↔
      ∀ t ∈ I, ∀ z ∈ U, errorTerm a c W t (z 0) = -errorTerm b d V t (z 1) := by
  have e (t) (ht : t ∈ I) (z) (hz : z ∈ U) :=
    mixed_action a b c d (hw.spatial t ht _ (mem_proj 0 hz)) (hv.spatial t ht _ (mem_proj 1 hz))
  have h (t) (ht : t ∈ I) (z) (hz : z ∈ U) :
      HasDerivAt (fun s => mixed W V s z) (time W t (z 0) + time V t (z 1)) t :=
    (hw.has_time ht (mem_proj 0 hz)).add (hv.has_time ht (mem_proj 1 hz))
  constructor
  · intro he t ht z hz
    have hh := ((h t ht z hz).unique (he t ht z hz).2.2).trans (e t ht z hz).2
    unfold errorTerm
    linarith
  intro he t ht z hz
  refine ⟨((hw.mixed hv).spatial _ ht _ hz).contDiffAt,(e t ht z hz).1,
    (h t ht z hz).congr_deriv ?_⟩
  rw [(e t ht z hz).2]
  have hh := he _ ht _ hz
  unfold errorTerm at hh
  linarith

end Split
end Heat.Flows
