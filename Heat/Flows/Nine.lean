module

public import Heat.Flows.Cylinders
public import Heat.Flows.Conjugates
public import Heat.Flows.PlaneShift

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Quadratic

/-- The nine normalized pairs of the quadratic classification.
C has real and complex-conjugate specializations. The latter is expressed
as the real and imaginary parts of a single complex quadratic. -/
inductive Nine : Scalar → Scalar → Prop
  | diagonal (p q : ℝ) (hp : p ≠ 0) (hq : q ≠ 0) : Nine (D.x p) (D.y q)
  | cylinders (u v a b d e : ℝ) (hu : u^2+v^2 = 1) (ha : a^2+b^2 = 1)
      (hne : u*b-v*a ≠ 0) : Nine (RealC.x u v d) (RealC.x a b e)
  | conjugates (u v d e : ℝ) (hu : u^2-v^2 = 1) (hne : u*v ≠ 0) :
      Nine (ComplexC.x u v d e) (ComplexC.y u v d e)
  | sphere (a : ℝ) (ha : a ≠ 0) : Nine (S.x a) S.y
  | plane₁ (sq : Bool) (a b c k : ℝ) (hk : k ≠ 0) (hk' : k ≠ 1) :
      Nine (P.first sq) (P.second (P.aniso k) a b c)
  | plane₂ (sq : Bool) (a b c d : ℝ) (hd : d ≠ 0) :
      Nine (P.first sq) (P.second (P.parab d) a b c)
  | plane₃ (sq : Bool) (a b c u v d : ℝ) (hu : 0 < u) (hv : 0 < v) (he : u^2+v^2 = 1) :
      Nine (P.first sq) (P.second (P.tilted u v d) a b c)
  | jordan (a : ℝ) : Nine J.r (J.h a)
  | shifts (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) : Nine (Q.x a) (Q.y b)
  | harmonic (k : ℝ) (hk : 0 < k) : Nine (H.x k) (H.y k)

variable {f g : Scalar} {B : Set Point} {z : Point}

theorem Nine.data (h : Nine f g) : ∃ r s, OfDegreeTwo f r ∧ OfDegreeTwo g s := by
  cases h with
  | diagonal p q _ _ => exact ⟨_,_,D.x_data p,D.y_data q⟩
  | cylinders u v a b d e hu ha _ => exact ⟨_,_,RealC.x_data u v d hu,RealC.x_data a b e ha⟩
  | conjugates u v d e hu _ =>
      exact ⟨_,_,ComplexC.x_data u v d e hu,ComplexC.y_data u v d e⟩
  | sphere a _ => exact ⟨_,_,S.x_data a,S.y_data⟩
  | plane₁ sq a b c k _ _ =>
      exact ⟨_,_,P.first_data sq,P.second_data (P.aniso_data k) a b c⟩
  | plane₂ sq a b c d _ =>
      exact ⟨_,_,P.first_data sq,P.second_data (P.parab_data d) a b c⟩
  | plane₃ sq a b c u v d _ _ he =>
      exact ⟨_,_,P.first_data sq,P.second_data (P.tilted_data u v d he) a b c⟩
  | jordan a => exact ⟨_,_,J.r_data,J.h_data a⟩
  | shifts a b _ _ => exact ⟨_,_,Q.x_data a,Q.y_data b⟩
  | harmonic k _ => exact ⟨_,_,H.x_data k,H.y_data k⟩

/-- Every listed shape, with no exclusions beyond the given parameters
and regularity, has rank two in both senses at every point. -/
theorem Nine.ranks (h : Nine f g) (ho : IsOpen B) (hc : IsPreconnected B)
    (hr : ∀ x ∈ B, regular f g x) (hz : z ∈ B) : TwoRanks f g B z := by
  cases h with
  | diagonal _ _ hp hq => exact D.ranks ho hz hp hq (hr z hz)
  | cylinders _ _ _ _ _ _ hu ha hne => exact RealC.ranks ho hz hu ha hne (hr z hz)
  | conjugates _ _ _ _ hu hne => exact ComplexC.ranks ho hz hu hne (hr z hz)
  | sphere _ ha => exact S.ranks ho hz ha (hr z hz)
  | plane₁ _ _ _ _ k hk hk' =>
      exact P.shift hc hz (P.aniso_data k).smooth hr (P.ranks_one ho hz hk hk')
  | plane₂ _ _ _ _ d hd =>
      exact P.shift hc hz (P.parab_data d).smooth hr (P.ranks_two ho hz hd)
  | plane₃ _ _ _ _ u v d hu hv he =>
      exact P.shift hc hz (P.tilted_data u v d he).smooth hr (P.ranks_three ho hz hu hv he)
  | jordan _ => exact J.ranks ho hz (hr z hz)
  | shifts _ _ ha _ => exact Q.ranks ho hz ha (hr z hz)
  | harmonic _ hk => exact H.ranks ho hz hk (hr z hz)

end Quadratic
end Heat.Flows
