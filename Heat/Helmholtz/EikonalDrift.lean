module

public import Heat.Helmholtz.EikonalChart

@[expose] public section

/-! The harmonic and reciprocal drift laws on complex coordinates. -/

noncomputable section
namespace Heat.Helmholtz.Elliptic
open Flows Real Matrix Set Filter
open scoped Topology ContDiff ComplexConjugate

open Null (germs diff)
open Line (evaluate)

variable {p : Point} {f g h k l m u v w z : Q p} {A B C D E F N T L : V p}
  {i j : Fin 3} {a b : germs p}

open Recovery (Model Law System Rows)
open Singular (Vec3 Mat3)
open Roots (vec mat)

variable {M : Law} {X Y : Model p} {U W : Umbilic.Vec p}

variable {Y₀ : V p}

open Singular (direction Components)
open Umbilic (walk speed)

open Flows.Hol (coords harmonicAt gradC)
open Bivariate (step)

variable {q : Labels} {j : ℂ → ℂ} {w₀ : ℂ} {R : Labels → ℝ} {σ : ℝ}

open Recovery (pull pull_at table table_at table_tracks binary)

variable {x y : Scalar} {d : ℂ → ℂ}

def Drift (u : Q p) (d : ℂ → ℂ) :=
  (delta u = 0 ∧ d = fun _ => 0) ∨
  (IsUnit u ∧ ∃ n : ℝ, (n = 1 ∨ n = 2) ∧ u * delta u = emb p (Null.const p n) ∧
    d = fun z => (n : ℂ)/z)

lemma Potential.drift (h : Potential u) : ∃ d, Drift u d := by
  rcases h.2 with h|⟨hu,n,hn,he⟩
  · exact ⟨_,Or.inl ⟨h,rfl⟩⟩
  exact ⟨_,Or.inr ⟨hu,n,hn,he,rfl⟩⟩

lemma Drift.analytic (h : Drift u d) : AnalyticAt ℂ d (ev p u) := by
  rcases h with ⟨_,rfl⟩|⟨hu,n,_,_,rfl⟩
  · exact analyticAt_const
  exact analyticAt_const.div analyticAt_id (hu.map (ev p)).ne_zero

lemma Chart.analytic (h : Chart u x y) (hd : Drift u d) :
    AnalyticAt ℂ d (coords (pair x y p)) := by rw [h.value];exact hd.analytic

def Chart.lift (h : Chart u x y) (ha : AnalyticAt ℂ d (coords (pair x y p))) : Q p :=
  ⟨Null.atPoint ((Flows.Hol.real_analytic ha).comp h.sub.pair_ana),
   Null.atPoint ((Flows.Hol.imag_analytic ha).comp h.sub.pair_ana)⟩

lemma Chart.lift_zero (h : Chart u x y) : h.lift (d := fun _ => 0) analyticAt_const = 0 := by
  rfl

lemma Chart.reciprocal (h : Chart u x y) (hu : IsUnit u)
    (n : ℝ) (ha : AnalyticAt ℂ (fun z => (n : ℂ)/z) (coords (pair x y p))) :
    u * h.lift ha = emb p (Null.const p n) := by
  have hn : coords (pair x y p) ≠ 0 := by rw [h.value];exact (hu.map (ev p)).ne_zero
  have hc : ContinuousAt (coords ∘ pair x y) p := coords.continuousAt.comp h.sub.pair_cont
  have he : ∀ᶠ w in 𝓝 p, coords (pair x y w) * (n / coords (pair x y w)) = n := by
    filter_upwards [hc.eventually_ne hn] with w hw using mul_div_cancel₀ _ hw
  have hr := (Flows.Hol.real_analytic ha).comp h.sub.pair_ana
  have hi := (Flows.Hol.imag_analytic ha).comp h.sub.pair_ana
  apply eq
  · rw [real_mul,← h.left,← h.right]
    change Null.atPoint ((h.sub.aa.mul hr).sub (h.sub.ab.mul hi)) = _
    rw [emb_re]
    change _ = Null.atPoint (show AnalyticAt ℝ (fun _ : Point => n) p from analyticAt_const)
    rw [Null.eq_iff]
    filter_upwards [he] with w hw
    have hv := congrArg Complex.re hw
    rw [Complex.mul_re,Flows.Hol.coord_re,Flows.Hol.coord_im] at hv
    simpa [Flows.Hol.realPart,Flows.Hol.imagPart,pair] using hv
  · rw [imag_mul,← h.left,← h.right]
    change Null.atPoint ((h.sub.aa.mul hi).add (h.sub.ab.mul hr)) = _
    rw [emb_im,Null.zero_iff]
    filter_upwards [he] with w hw
    have hv := congrArg Complex.im hw
    rw [Complex.mul_im,Flows.Hol.coord_re,Flows.Hol.coord_im] at hv
    simpa [Flows.Hol.realPart,Flows.Hol.imagPart,pair] using hv

lemma Chart.drift (h : Chart u x y) (hd : Drift u d) :
    delta u = h.lift (h.analytic hd) := by
  rcases hd with ⟨h₀,rfl⟩|⟨hu,n,hn,he,rfl⟩
  · exact h₀.trans h.lift_zero.symm
  exact hu.mul_left_cancel (he.trans (h.reciprocal hu n (h.analytic (Or.inr ⟨hu,n,hn,he,rfl⟩))).symm)

end Heat.Helmholtz.Elliptic
