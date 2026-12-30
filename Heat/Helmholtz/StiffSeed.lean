module

public import Heat.Helmholtz.StiffAtlas

@[expose] public section

/-! Embedding an ordinary analytic chart into one of the three finite atlases. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace Stiff
open Null (germs diff diff_add diff_sub diff_mul diff_const)
open Line (evaluate vanish)
variable {o : Point} {F G r : germs o} {j k m n : ℕ}

open Ray (Sense Graded Steady)
variable {Ω I J : Type*} [Fintype J] {p : Ω → Point} {s : I → Batch p} {u : J → Batch p}
  {x : Ω} {v : J → ℝ} {f g : Batch p}

open Ray (cart atCart)
variable {D : Bundle p} {z : ComplexBatch p} {b : Bool}

open Realize (Send Transfer)
variable {φ : Transfer s o} {T : Slot → germs o} {y : Slot → ℝ}

open Null (atPoint)
open Fiber.Envelope (shear_ana)
open Metric (ball)
variable {a b' c l : Scalar} {S : Cylinder.Spec} {G : ℝ → ℝ} {U : Set Point} {ε : ℝ}


lemma chart_waves (ha : AnalyticAt ℝ a o) (hb : AnalyticAt ℝ b' o)
    (hc : AnalyticAt ℝ c o) (h : ScalarJet.Chart S a b' c l G o) :
    waves h.solution.field = ![Null.atPoint ha,Null.atPoint hb,Null.atPoint hc] := by
  let D := h.solution.data
  have hl := (Null.eq_iff ha D.left).mpr (h.mono fun _ hy => hy.2.1)
  have hm := (Null.eq_iff hb D.mode).mpr (h.mono fun _ hy => hy.2.2.1)
  have hr := (Null.eq_iff hc D.right).mpr (h.mono fun _ hy => hy.2.2.2)
  funext i
  fin_cases i
  · rw [hl]
    have he := shear_point D.label D.mode (-S.k)
    rw [map_neg,neg_mul,←sub_eq_add_neg] at he
    exact he.symm
  · exact hm.symm
  exact hr.symm

lemma valid_cell {A : ScalarJet.Field S o} {I : ScalarJet.Cell} (h : I.Valid A) :
    ∃ b z, Valid A z b := by
  cases I with
  | ordinary => exact ⟨none,0,h,rfl⟩
  | simple τ =>
    obtain ⟨z,_,hz⟩ := h
    exact ⟨some false,z,hz⟩
  | double τ =>
    obtain ⟨z,_,hz⟩ := h
    exact ⟨some true,z,hz⟩

def Includes (S : Cylinder.Spec) (a b c : Scalar) (o : Point) :=
  ∃ G : ℝ → ℝ, ∃ h : ScalarJet.Chart S a b c (Fiber.Envelope.shear a b S.k) G o,
  ∃ i z, ∃ h₁ : Valid h.solution.field z i,
  ∃ h₂ : evaluate o (Ray.detector (rates S o) (waves h.solution.field)) ≠ 0,
    let r : Seed i := ⟨o,S,h.solution.field,z,h₁,h₂⟩
    Ray.Ordinary a b c o ∧
      ∃ ha : AnalyticAt ℝ a o, ∃ hb : AnalyticAt ℝ b o, ∃ hc : AnalyticAt ℝ c o,
      modes (Ray.sample (atlas i) r) = ![Null.atPoint ha,Null.atPoint hb,Null.atPoint hc]

lemma covers (ha : AnalyticAt ℝ a o) (hb : AnalyticAt ℝ b' o)
    (hc : AnalyticAt ℝ c o) (hd : S.Distinct) (hr : Ray.Ordinary a b' c o)
    (h : ScalarJet.Controls U S a b' c o) : Includes S a b' c o := by
  obtain ⟨G,I,he,hI,_⟩ := h
  obtain ⟨b,z,hb'⟩ := valid_cell hI
  refine ⟨G,he,b,z,hb',?_,hr,ha,hb,hc,?_⟩
  · rw [chart_waves ha hb hc he]
    exact (Ray.detect ha hb hc (r:=rates S o) (μ:=S.μ) (ν:=S.ν) (σ:=S.σ) rfl rfl rfl).mpr
      ⟨hd,hr⟩
  exact chart_waves ha hb hc he

end Stiff

end Heat.Helmholtz.Rational
