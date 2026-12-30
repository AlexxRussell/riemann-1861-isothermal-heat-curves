module

public import Heat.Helmholtz.EikonalODE

@[expose] public section

/-! Complete characterization of every real basic eigenmode over a regular complex potential. -/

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

def Represents (u : Q p) (d : ℂ → ℂ) (σ : ℝ) (a : germs p) :=
  ∃ j, Solution σ d j (ev p u) ∧ ∃ x y, ∃ h : Chart u x y,
    ∃ ha : AnalyticAt ℝ (Flows.Hol.realPart j) (pair x y p),
      Null.atPoint (ha.comp h.sub.pair_ana) = a

lemma Chart.eigen (h : Chart u x y) (hr : Regular u) (hd : Drift u d)
    (hj : AnalyticAt ℂ j (coords (pair x y p))) :
    Line.Eigen σ (table h.sub (Flows.Hol.real_analytic hj) 0 0) ↔
      ∀ᶠ w in 𝓝 (coords (pair x y p)), (ODE σ d j w).re = 0 := by
  have ha := Flows.Hol.real_analytic hj
  have hh : ∀ᶠ z in 𝓝 (pair x y p), harmonicAt (Flows.Hol.realPart j) z :=
    (coords.continuousAt.eventually hj.eventually_analyticAt).mono fun _ he =>
      Flows.Hol.real_harmonic he
  rw [hr.eigen (h.tracks ha),h.harmonic,h.remainder hd,and_iff_right hh,real_germ σ d hj]

lemma Represents.basic (h : Represents u d σ a) :
    walk (transverse u) a = 0 := by
  obtain ⟨j,_,x,y,h,ha,rfl⟩ := h
  rw [← table_at h.sub ha]
  exact track_basic (h.tracks ha) _ _

lemma Represents.eigen (h : Represents u d σ a) (hr : Regular u) (hd : Drift u d) :
    Line.Eigen σ a := by
  obtain ⟨j,hj,x,y,h,ha,rfl⟩ := h
  rw [← h.value] at hj
  rw [← table_at h.sub ha,h.eigen hr hd hj.analytic]
  exact hj.real

theorem Regular.mode (hr : Regular u) (hd : Drift u d) :
    walk (transverse u) a = 0 ∧ Line.Eigen σ a ↔ Represents u d σ a := by
  constructor
  · rintro ⟨hb,he⟩
    obtain ⟨x,y,h⟩ := hr.chart
    obtain ⟨R,ha,rfl⟩ := h.descend hb
    have hh := (h.harmonic ha).mp ((hr.eigen (h.tracks ha)).mp he).1
    obtain ⟨j,hj,hg⟩ := holomorphic_lift ha hh
    have hk : table h.sub (Flows.Hol.real_analytic hj) 0 0 = table h.sub ha 0 0 := by
      rw [table_at,table_at,Null.eq_iff]
      exact h.sub.pair_cont.eventually hg
    rw [← hk,h.eigen hr hd hj] at he
    obtain ⟨J,hJ,hE⟩ := normalized_solution (h.analytic hd) hj he
    have hR := Flows.Hol.real_analytic hJ.analytic
    rw [h.value] at hJ
    refine ⟨J,hJ,x,y,h,hR,?_⟩
    rw [table_at,Null.eq_iff]
    exact h.sub.pair_cont.eventually (hE ▸ hg)
  exact fun h => ⟨h.basic,h.eigen hr hd⟩

end Heat.Helmholtz.Elliptic
