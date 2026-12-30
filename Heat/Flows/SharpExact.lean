module

public import Heat.Flows.SharpBasis

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Sharp
open Quadratic FiniteHeat

variable {a b c : ℝ} {x p d w : Point} {B : Set Point} {I : Set ℝ}
    {f g : Scalar} {E : Point → Point → Prop} {s : ℝ}


lemma exact_basis (v : Coeff 6) :
    W₆ v = (D.pencil6 (1/(-2)) 1).poly (changeBasis v) ∘ pair (D.x (1/(-2))) (D.y 1) := by
  funext p
  have he : D.x (-(1/2)) p = -(X (-2) 1 p)/2 := by unfold X D.x;ring
  have h₂ : (√3)^2 = 3 := sq_sqrt (by norm_num)
  have h₃ : (√3)^3 = 3*√3 := by rw [pow_succ,h₂]
  norm_num [Function.comp_apply,Six.Pencil.poly,changeBasis,Six.quadratic,Six.cubic,
    Six.Pencil.last,Six.Pencil.R,Six.Pencil.S,Six.Pencil.T,Six.Pencil.U,D.pencil6,
    W₆,w₁,w₂,alpha,beta,pair,Y]
  rw [he]
  ring_nf
  rw [h₂,h₃]
  ring

/-- The two characteristic slopes and the difference of their cubes
give exactly the six independent initial data in the indefinite case. -/
theorem exact_W₆ (he : Six.Pencil.Fits patch (X (-2) 1) (Y 1) E) (hi : IsOpen I)
    (hj : IsPreconnected I) (hs : s ∈ I) (T : ℝ → Scalar) :
    solves patch E I T ↔ ∃! v : Coeff 6, Snapshot.Agrees patch I T (Six.advance s (W₆ v)) := by
  have hh := (scaled_six (open_ball _ _) connected (by norm_num : (-2:ℝ) ≠ 0)
    indefinite.2.1.reg (by norm_num [D.pencil6_regular]) he hi hj hs).2 T
  have hm (v : Coeff 6) : Six.advance s (W₆ v) =
      (D.pencil6 (1/(-2)) 1).temperature (D.x (1/(-2))) (D.y 1) s (changeBasis v) := by
    rw [exact_basis]
    rfl
  constructor
  · intro ht
    obtain ⟨w,hw,hu⟩ := hh.mp ht
    obtain ⟨v,rfl⟩ := basis_bijective.2 w
    refine ⟨v,by simpa only [hm,patch] using hw,?_⟩
    intro z hz
    rw [hm] at hz
    exact basis_bijective.1 (hu _ hz)
  rintro ⟨v,hv,hu⟩
  apply hh.mpr
  rw [hm] at hv
  refine ⟨changeBasis v,hv,?_⟩
  intro w hw
  obtain ⟨z,rfl⟩ := basis_bijective.2 w
  exact congrArg changeBasis (hu z (by simpa only [hm,patch] using hw))

end Sharp
end Heat.Flows
