module

public import Heat.Helmholtz.WitnessSection

@[expose] public section

/-! A 2-by-2 curvature minor suffices. Derivatives of the tangent scale and of the common profile factor cancel. -/

noncomputable section
namespace Heat.Helmholtz.Witness
open Flows Real Matrix Set Filter
open scoped Topology ContDiff

variable {x p : Point} {U : Set Point} {μ ν σ : ℝ}
  {a b c u v f g : Scalar}
variable {W : Point → Point} {s ρ P Q M N : Scalar} {i j : Fin 3}

lemma minor_zero {X Y : Point} (h : X ⨯₃ Y = 0) (i j : Fin 3) :
    X i * Y j - X j * Y i = 0 := by
  have ha := congrFun h 0
  have hb := congrFun h 1
  have hc := congrFun h 2
  simp only [cross_apply,Matrix.cons_val,Pi.zero_apply] at ha hb hc
  fin_cases i <;> fin_cases j <;> norm_num <;> linarith

lemma Slice.curved (h : Slice U a b W ρ) (hx : x ∈ U) (hn : ρ x ≠ 0)
    (hi : ∀ y ∈ U, Flows.gram a b y i = f y) (hj : ∀ y ∈ U, Flows.gram a b y j = g y)
    (hf : Along W f P) (hg : Along W g Q) (hp : Along W P M) (hq : Along W Q N)
    (hk : P x * N x - Q x * M x ≠ 0) : wedge a b x ≠ 0 := by
  intro hw
  have he := minor_zero hw i j
  rw [h.first hi hf _ hx,h.first hj hg _ hx,h.second hx hi hf hp,h.second hx hj hg hq] at he
  apply mul_ne_zero (pow_ne_zero 3 hn) hk
  linear_combination he

lemma Slice.scaled (h : Slice U a b W ρ) (hx : x ∈ U) (hn : ρ x ≠ 0)
    (hi : ∀ y ∈ U, Flows.gram a b y i = f y) (hj : ∀ y ∈ U, Flows.gram a b y j = g y)
    (hf : Along W f (fun y => s y * P y)) (hg : Along W g (fun y => s y * Q y))
    (hp : Along W P M) (hq : Along W Q N)
    (hs : ∀ y, AnalyticAt ℝ s y) (ht : s x ≠ 0)
    (hk : P x * N x - Q x * M x ≠ 0) : wedge a b x ≠ 0 := by
  have hd : Along W s (adv W s) := ⟨hs,fun _ => rfl⟩
  apply h.curved hx hn hi hj hf hg (hd.mul hp) (hd.mul hq)
  intro he
  apply mul_ne_zero (pow_ne_zero 2 ht) hk
  linear_combination he

end Heat.Helmholtz.Witness
