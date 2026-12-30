module

public import Heat.Flows.SharpRadial
public import Heat.Flows.SharpExact

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Sharp
open Quadratic FiniteHeat

variable {a b c : ℝ} {x p d w : Point} {B : Set Point} {I : Set ℝ}
    {f g : Scalar} {E : Point → Point → Prop} {s : ℝ}


def explicit (t : ℝ) (x : Point) :=
  X 1 2 x ^ 2 + 3*X 1 2 x*Y (-1) x + 121*Y (-1) x +
  t*(16*X 1 2 x-6*Y (-1) x+484)-28*t^2

theorem explicit_eq : explicit = polynomial 1 2 (-1) 3 121 := by
  funext t x
  unfold explicit polynomial heatPoly start quadraticForm speed U V last
  unfold U V
  ring

/-- Every nonempty open subdomain suffices. The polynomial and its
linear correction are fixed on the entire radius-four ball. -/
theorem indefinite_infinite (ho : IsOpen B) (hn : B.Nonempty) (hb : B ⊆ ball 0 4)
    (hr : ∀ x ∈ B, offAxes x) :
    det (direction 1 2 (-1)) = -64 ∧ rankSix (X 1 2) (Y (-1)) ∧
    (∀ x ∈ B, TwoRanks (X 1 2) (Y (-1)) B x) ∧
    Witness (X 1 2) (Y (-1)) B explicit ∧
    ∀ {E : Point → Point → Prop} {I : Set ℝ},
      Six.Pencil.Fits B (X 1 2) (Y (-1)) E → ∀ hi : IsOpen I, I.Nonempty →
      (¬ FiniteDimensional ℝ (Fields.space ho hi E)) ∧
      ∀ W, RadialHeat (Y (-1) '' B) I W → solves B E I (fun t => W t ∘ Y (-1)) := by
  have h (x) (hx : x ∈ B) := (submersion_iff (x := x)).mpr (hr _ hx)
  refine ⟨by norm_num [fibre_type],killing_rank one_ne_zero (by norm_num) (by norm_num),
    fun _ hx => ranks ho one_ne_zero (by norm_num) (by norm_num) hx (h _ hx),?_,?_⟩
  · rw [explicit_eq]
    exact polynomial_witness (by norm_num) h (fun _ hx => indefinite_jac (hb hx))
  intro E I he hi ht
  obtain ⟨x,hx⟩ := hn
  exact ⟨infinite ho hi ht hx (h x hx) he,fun _ hw => all_radial ho hi he hw⟩

theorem sample_ball :
    ball ![1,1,1] (1/2) ⊆ ball 0 4 ∧ ∀ x ∈ ball ![1,1,1] (1/2), offAxes x := by
  have h (x) (hx : x ∈ ball ![1,1,1] (1/2)) (i : Fin 3) : 1/2 < x i ∧ x i < 3/2 := by
    have he := hx.2
    simp at he
    fin_cases i <;> norm_num <;> constructor <;>
      nlinarith [sq_nonneg (x 0-1),sq_nonneg (x 1-1),sq_nonneg (x 2-1)]
  constructor
  · intro x hx
    refine ⟨by norm_num,?_⟩
    simp only [Set.mem_ofPred_eq,Pi.zero_apply,sub_zero]
    have hh (i : Fin 3) : x i ^ 2 < (3/2:ℝ)^2 := by
      obtain ⟨hl,hu⟩ := h x hx i
      nlinarith
    linarith [hh 0,hh 1,hh 2]
  intro x hx
  exact Or.inl (mul_ne_zero (by linarith [(h _ hx 0).1]) (by linarith [(h _ hx 1).1]))

end Sharp
end Heat.Flows
