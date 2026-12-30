module

public import Heat.Flows.SharpScale
public import Heat.Flows.SharpPolynomial
public import Heat.Flows.SharpRank

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Sharp
open Quadratic FiniteHeat

variable {a b c : ℝ} {x p d w : Point} {B : Set Point} {I : Set ℝ}
    {f g : Scalar} {E : Point → Point → Prop} {s : ℝ}


lemma proportional_iff (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    (∃ r : ℝ, gram (X a b) (Y c) x = r • direction a b c) ↔
      X a b x = 0 ∧ Y c x = 0 := by
  rw [gr]
  constructor
  · rintro ⟨r,hr⟩
    have h := congrFun hr 1
    have h₁ : x 2 ^ 2 = r := by
      apply mul_right_cancel₀ (show 4*b*c ≠ 0 by positivity)
      simpa [direction] using h
    rw [← h₁] at hr
    have hz := add_right_cancel (hr.trans (zero_add _).symm)
    exact ⟨by simpa [ha] using congrFun hz 0,by simpa using congrFun hz 2⟩
  rintro ⟨h,k⟩
  refine ⟨x 2^2,?_⟩
  rw [h,k]
  apply three_coords <;> simp

/-- The proportionality condition may be tested on any intermediate
fibre, including a single arc. -/
theorem proportional (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hr : regular (X a b) (Y c) x)
    (hB : ∀ y ∈ B, X a b y = X a b x ∧ Y c y = Y c x)
    (hv : ∃ y ∈ B, gram (X a b) (Y c) y ≠ gram (X a b) (Y c) x) :
    (∀ y ∈ B, ∃ r : ℝ, gram (X a b) (Y c) y = r • gram (X a b) (Y c) x) ↔
      X a b x = 0 ∧ Y c x = 0 := by
  constructor
  · intro h
    obtain ⟨y,hy,hne⟩ := hv
    obtain ⟨r,hr'⟩ := h y hy
    have hn : r-1 ≠ 0 := sub_ne_zero.mpr fun e => hne (by simpa [e] using hr')
    have hq : (r-1) • gram (X a b) (Y c) x = (y 2^2-x 2^2) • direction a b c := by
      rw [sub_smul,one_smul,← hr',gr,gr,(hB y hy).1,(hB y hy).2,add_sub_add_left_eq_sub,
        sub_smul]
    apply (proportional_iff ha hb hc).mp
    exact ⟨(r-1)⁻¹ * (y 2^2-x 2^2),by rw [mul_smul,← hq,inv_smul_smul₀ hn]⟩
  rintro ⟨h,k⟩
  have h₀ : x 2 ≠ 0 := by
    intro he
    have hh : x 0 = 0 := by simpa [X,he,ha] using h
    change Helmholtz.tangent _ _ _ ≠ 0 at hr
    rw [tangent_eq] at hr
    apply hr
    apply three_coords <;> simp [hh,he]
  intro y hy
  refine ⟨y 2^2 / x 2^2,?_⟩
  rw [gr,gr,(hB y hy).1,(hB y hy).2,h,k]
  have hz : (![4*a*0,0,4*0] : Point) = 0 := by apply three_coords <;> simp
  rw [hz,zero_add,zero_add,← mul_smul,div_mul_cancel₀ _ (pow_ne_zero _ h₀)]

end Sharp
end Heat.Flows
