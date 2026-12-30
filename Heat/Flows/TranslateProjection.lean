module

public import Heat.Flows.TranslateSlices

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Transnormal
open Quadratic Thermal Bivariate Split FiniteHeat Heat.Helmholtz
open scoped ContDiff

variable {B U : Set Point} {a b f : Scalar} {x : Point} {I J : Set ℝ} {u : ℝ → Scalar}
    {E : Point → Point → Prop} {A : Labels → Point} {W : Labels → Labels}
    {p : Labels} {F : Labels → ℝ} {t s : ℝ} {L M : ℝ → ℝ → ℝ}


namespace Translation
variable {l m n z : ℝ → ℝ} {k d μ α β γ δ : ℝ} {v w : Coeff 4}

variable {P : Model}

lemma d_left (v : Coeff 4) (s : ℝ) :
    deriv (fun r => v 0 + v 1*r) s = v 1 := by
  simp

lemma d_right (P : Model) (v : Coeff 4) (s : ℝ) :
    deriv (fun r => v 2 + v 3*P.shape r) s = v 3*deriv P.shape s :=
  (((P.analytic s).differentiableAt.hasDerivAt.const_mul (v 3)).const_add (v 2)).deriv

lemma dd_right (P : Model) (v : Coeff 4) (s : ℝ) :
    deriv (deriv (fun r => v 2 + v 3*P.shape r)) s = v 3 * deriv (deriv P.shape) s := by
  rw [funext (d_right P v)]
  exact ((P.analytic s).deriv.differentiableAt.hasDerivAt.const_mul _).deriv

lemma slice_lap (h : Chart P B a b) (hx : x ∈ B) (v : Coeff 4) :
    laplacian (slice P a b v) x = slice P a b (generator P.rate P.tailRate v) x := by
  refine (section_lap h hx (l_analytic (a x) v) (m_analytic P (a x) v)).trans ?_
  rw [d_left,dd_right,d_right,funext (d_left v),deriv_const]
  exact P.project _ _ _

lemma stable_slice (h : Chart P B a b) (he : Six.Pencil.Fits B a b E) (v : Coeff 4) :
    stable B E (slice P a b v) := by
  intro n
  have aux : ∃ w, EqOn (laplacian^[n] (slice P a b v)) (slice P a b w) B := by
    induction n with
    | zero => exact ⟨v,fun _ _ => rfl⟩
    | succ n ih =>
      obtain ⟨w,hw⟩ := ih
      rw [Function.iterate_succ_apply']
      exact ⟨_,fun _ hy => (lap_congr (hw.eventuallyEq_of_mem (h.dom.mem_nhds hy))).trans
        (slice_lap h hy w)⟩
  obtain ⟨w,hw⟩ := aux
  have hz := slice_spatial h he w
  exact ⟨fun _ hy => (hz.1 _ hy).congr (hw.symm.eventuallyEq_of_mem (h.dom.mem_nhds hy)),
    fun y hy z hz' e => (hw hy).trans ((hz.2 y hy z hz' e).trans (hw hz').symm)⟩

end Translation
end Transnormal
end Heat.Flows
