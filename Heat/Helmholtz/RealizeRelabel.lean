module

public import Heat.Helmholtz.RealizeWedge

@[expose] public section

/-! The rank and determinant survive the fixed relabelling back to the original eigenmodes. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace Realize
open Finset

open Null (germs)
open Line (evaluate)
variable {Ω I J : Type*} {p : Ω → Point} {o : Point} {s : I → Batch p}
  {f g : Batch p} {i : Fin 3}

variable {L : System87} {u : Index → Batch p}

open Recovery (ChartType Slots Indices)
variable {k : ChartType} {l : Fin 4} {y : Index → ℝ}

variable {H : Family p} {φ : Transfer s o} {t : Index → germs o}
  {a b c : germs o}

open Fiber (Submersion NormalizedLine Ordinary parameter)
variable {A B C : Scalar} {F : Labels → ℝ} {M : Recovery.Law}

variable {X : ℕ → ℕ → Batch p} {Y : Recovery.Rows o}

variable {σ : ℝ} {P : Recovery.Patch M A B C σ o}

open Umbilic (walk transport)
open Singular (gramVec alongGram secondGram)
variable {μ ν : ℝ} {W : Recovery.Model o}

open Fiber (mix mix_left mix_right)

structure Core (A B C : Scalar) (σ : ℝ) (o : Point) : Prop extends Seed A B o where
  third : ∀ᶠ y in 𝓝 o, AnalyticAt ℝ C y ∧ laplacian C y = σ*C y
  flat : ∀ᶠ y in 𝓝 o, Taylor.tripleDet A B C y = 0

lemma core (P : Recovery.Patch M A B C σ o) : Core A B C σ o := by
  let h := P.ordinary.submersion
  have hC : AnalyticAt ℝ C o := (P.analytic.comp h.pair_ana).congr P.formula.symm
  have hc : Recovery.table h P.analytic 0 0 = Null.atPoint hC :=
    (Recovery.table_at h P.analytic).trans ((Null.eq_iff _ hC).mpr P.formula.symm)
  have hl := (P.ordinary.equivalence P.analytic).mpr P.equation
  have he : Line.Eigen σ (Null.atPoint hC) := by
    rw [←hc,Recovery.table_at]
    exact Line.eigen_of _ hl
  have hz : Umbilic.walk P.model.field (Null.atPoint hC) = 0 := by
    rw [←hc]
    exact Singular.kill_row (X:=P.model) (Recovery.table_tracks h P.analytic) _ _
  have hr := Singular.rank_at h.aa h.ab hC h.reg (by rw [dotProduct_comm];exact hz)
  exact ⟨seed P,Singular.eigen_at hC he,hr.mono fun _ hy => (Taylor.plane_iff.mp hy).1⟩

lemma Core.linear (h : Core A B C σ o) {r s u v : ℝ} (hn : r*v-s*u ≠ 0) :
    Core (mix A B r s) (mix A B u v) C σ o := by
  refine ⟨⟨h.toSubmersion.mixed hn,?_,?_⟩,h.third,?_⟩
  · rw [h.toSubmersion.mix_first]
    exact smul_ne_zero hn (fun hh => h.varying (gramAction_inj hn (hh.trans (map_zero _).symm)))
  · filter_upwards [h.toSubmersion.near,h.line,(anaFirst h.aa h.ab).continuousAt.eventually_ne
      h.varying] with x hx hw hv
    exact hx.mix_wedge _ _ _ _ hv hw
  filter_upwards [h.toSubmersion.near,h.flat] with x hx hf
  rw [Taylor.tripleDet,hx.mix_t,dotProduct_smul,show gradient C x ⬝ᵥ tangent A B x = 0
    from hf,smul_zero]

lemma unmix (A B : Scalar) : mix A (A+B) (-1) 1 = B := by
  funext x
  simp [mix]

lemma original (P : Recovery.Cover k A B C μ ν σ o) : Core A B C σ o := by
  cases k
  · exact core P
  · have h : Core B A C σ o := core P
    simpa only [mix_right,mix_left] using h.linear (r:=0) (s:=1) (u:=1) (v:=0) (by norm_num)
  have h : Core A (A+B) C σ o := core P
  simpa only [mix_left,unmix] using h.linear (r:=1) (s:=0) (u:=-1) (v:=1) (by norm_num)

end Realize

end Heat.Helmholtz.Rational
