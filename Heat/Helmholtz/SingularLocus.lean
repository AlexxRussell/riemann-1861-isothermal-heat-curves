module

public import Heat.Helmholtz.SingularLine

@[expose] public section

/-! Pass from germs to the vertical Gram derivatives on a neighborhood. -/

noncomputable section
namespace Heat.Helmholtz.Singular
open Flows Real Matrix Set Filter
open scoped Topology ContDiff

open Null (germs diff diff_add diff_sub diff_mul diff_const diff_neg)
open Line (evaluate grad_sub)
open Umbilic (Vec walk H speed H_symm grad_add grad_mul walk_zero walk_const
    walk_add walk_sub walk_mul walk_dot transport_add transport_sub transport_smul)
local notation "D" => Umbilic.transport
open Recovery (Model Law System Spatial Agreement Cube Harmonic Kernel metric_formula cube
    strand prior level level_eq lower_grad down same same_mem modI)

open Recovery (Cover ChartType)

variable {p : Point} {μ ν σ κ r s : ℝ} {a b c d e f : Scalar} {B : Set Point}
  {k : ChartType} {X Y : Model p} {M : Law}

open Line (pack dot_pack grad_at cross_pack)

lemma separate_iff (ha : AnalyticAt ℝ a p) (hb : AnalyticAt ℝ b p) :
    Separate (Null.atPoint ha) (Null.atPoint hb) ↔ Flows.regular a b p := by
  constructor
  · intro h hz
    have he := (h.map (evaluate p)).ne_zero
    rw [grad_at,grad_at,cross_pack,dot_pack,Line.evaluate_at] at he
    apply he
    change (gradient a p ⨯₃ gradient b p) ⬝ᵥ (gradient a p ⨯₃ gradient b p) = 0
    rw [hz,zero_dotProduct]
  intro h
  apply Recovery.unit
  rw [grad_at,grad_at,cross_pack,dot_pack,Line.evaluate_at]
  exact (dot_pos h).ne'

lemma gram_at (ha : AnalyticAt ℝ a p) (hb : AnalyticAt ℝ b p) :
    gramVec (Null.atPoint ha) (Null.atPoint hb) = pack (anaGram ha hb) := by
  rw [gramVec,Umbilic.speed,Umbilic.speed,grad_at,grad_at,dot_pack,dot_pack,dot_pack]
  funext i
  fin_cases i <;> rfl

lemma along_at (ha : AnalyticAt ℝ a p) (hb : AnalyticAt ℝ b p) :
    alongGram (Null.atPoint ha) (Null.atPoint hb) = pack (anaFirst ha hb) := by
  rw [alongGram,direction,grad_at,grad_at,cross_pack,gram_at,Umbilic.transport_pack]
  rfl

lemma second_at (ha : AnalyticAt ℝ a p) (hb : AnalyticAt ℝ b p) :
    secondGram (Null.atPoint ha) (Null.atPoint hb) = pack (anaSecond ha hb) := by
  rw [secondGram,direction,grad_at,grad_at,cross_pack,along_at,Umbilic.transport_pack]
  rfl

lemma line_at (ha : AnalyticAt ℝ a p) (hb : AnalyticAt ℝ b p)
    (h : LineSeed (Null.atPoint ha) (Null.atPoint hb)) :
    Helmholtz.first a b p ≠ 0 ∧ ∀ᶠ y in 𝓝 p, wedge a b y = 0 := by
  obtain ⟨ha',hw,_⟩ := h
  rw [along_at] at ha'
  rw [along_at,second_at,cross_pack] at hw
  have hh (j : Fin 3) := (Null.zero_iff (anaCoord (anaWedge ha hb) j)).mp (congrFun hw j)
  exact ⟨ha',(eventually_all.mpr hh).mono fun _ hy => funext hy⟩

end Heat.Helmholtz.Singular
