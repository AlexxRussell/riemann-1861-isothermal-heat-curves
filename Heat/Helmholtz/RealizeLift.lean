module

public import Heat.Helmholtz.RealizeEvaluation

@[expose] public section

/-! Finite real tests for realization of an analytic germ carrying the polynomial and differential identities of an entire family. -/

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

variable {K : Type} {L : SystemN K} {u : K → Batch p}

def Starts (L : SystemN K) (u : K → Batch p) (o : Point) (y : K → ℝ) :=
  ∃ φ : Transfer (extend L u) o, ∀ j, evaluate o (φ.map (gen (extend L u) (.inl j))) = y j

lemma lifted (h : Graph L u) {y : K → ℝ} (hy : Starts L u o y) :
    Compatible (gen (extend L u)) (extend L y) := by
  obtain ⟨φ,hφ⟩ := hy
  let χ := (evaluate o).comp φ.map
  have he : χ ∘ gen (extend L u) = extend L y := by
    funext i
    rcases i with j|⟨i,j⟩
    · exact hφ j
    have hi : applyAt (fun t => gen (extend L u) (.inl t)) (L.den i j) *
        gen (extend L u) (.inr (i,j)) = 1 := by
      apply Subtype.ext
      change (algebra (extend L u)).subtype
        (applyAt (fun t => gen (extend L u) (.inl t)) (L.den i j) *
          gen (extend L u) (.inr (i,j))) = (1 : Batch p)
      rw [map_mul,map_applyAt]
      exact h.inverse i j
    have hh := congrArg χ hi
    rw [map_mul,map_applyAt,map_one,
      show χ ∘ (fun t => gen (extend L u) (.inl t)) = y from funext hφ] at hh
    change χ (gen (extend L u) (.inr (i,j))) = Ring.inverse (applyAt y (L.den i j))
    have hu : IsUnit (applyAt y (L.den i j)) := isUnit_iff_exists_inv.mpr ⟨_,hh⟩
    exact hu.mul_left_cancel (hh.trans (Ring.mul_inverse_cancel _ hu).symm)
  intro q hq
  rw [←he,←map_applyAt,hq,map_zero]

lemma Graph.finite [Fintype K] (h : Graph L u) :
    ∃ P : Finset (Poly (Augment K)), ∀ o y, Starts L u o y ↔
      ∀ q ∈ P, applyAt (extend L y) q = 0 := by
  obtain ⟨P,hP⟩ := finite_test (gen (extend L u))
  refine ⟨P,fun o y => ?_⟩
  rw [←hP]
  refine ⟨lifted h,fun he => ?_⟩
  obtain ⟨φ,hφ,hd⟩ := h.invariant.image o he
  exact ⟨⟨h.invariant,φ,hd⟩,fun j => hφ (.inl j)⟩

end Realize

end Heat.Helmholtz.Rational
