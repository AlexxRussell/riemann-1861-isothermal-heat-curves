module

public import Heat.Flows.HolClassification
public import Heat.Flows.Models

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Hol
open Quadratic Split Bivariate
open scoped ContDiff

variable {B : Set Point} {I : Set ℝ} {a b : Scalar} {r s : ℝ} {d : Point} {A : Labels → Point}
    {t : ℝ} {x y : Point} {D : Form} {z : Labels} {U : Set Labels} {F : Profile}

variable {f g : Labels → ℝ} {w : ℂ} {j : ℂ → ℂ} {G : ℝ → ℂ → ℂ}

variable {c u : ℝ} {p : Space} {h : Space → ℝ}

open FiniteHeat

variable {E : Point → Point → Prop} {T : ℝ → Scalar} {z₀ : Point}


/-- For H, the profile obeys the ordinary complex heat equation. -/
theorem harmonic_square {k : ℝ} (hk : 0 < k)
    (ho : IsOpen B) (hc : Convex ℝ B) (hr : ∀ x ∈ B, regular (H.x k) (H.y k) x)
    (he : Six.Pencil.Fits B (H.x k) (H.y k) E)
    (hi : IsOpen I) (hj : IsPreconnected I) (hs : s ∈ I) (hz : z₀ ∈ B) :
    Classification B I E (H.x k) (H.y k) 1 0 s z₀ := by
  have hm : Model (H.x k) (H.y k) 0 0 ![1,0,1] (base 1 0) := by
    have h : base 1 0 = fun _ => ![1,0,0] := by funext z; simp [base]
    rw [h]
    exact H.model k
  exact classification hm ho hc hr (fun x hx => (H.ranks ho hx hk (hr x hx)).2) he hi hj hs hz

/-- For C with conjugate labels, no division by the complex label is
needed, even when zero lies in the interior of the image. -/
theorem complex_c {v l e k : ℝ} (hv : v^2-l^2=1) (hne : v*l ≠ 0)
    (ho : IsOpen B) (hc : Convex ℝ B)
    (hr : ∀ x ∈ B, regular (ComplexC.x v l k e) (ComplexC.y v l k e) x)
    (he : Six.Pencil.Fits B (ComplexC.x v l k e) (ComplexC.y v l k e) E)
    (hi : IsOpen I) (hj : IsPreconnected I) (hs : s ∈ I) (hz : z₀ ∈ B) :
    Classification B I E (ComplexC.x v l k e) (ComplexC.y v l k e) 0 4 s z₀ := by
  have hm : Model (ComplexC.x v l k e) (ComplexC.y v l k e) 4 0 ![1,0,1] (base 0 4) := by
    have h : base 0 4 = fun z => ![4*z 0,2*z 1,0] := by funext z; norm_num [base]
    rw [h]
    exact ComplexC.model hv k e
  exact classification hm ho hc hr
    (fun x hx => (ComplexC.ranks ho hx hv hne (hr x hx)).2) he hi hj hs hz

end Hol
end Heat.Flows
