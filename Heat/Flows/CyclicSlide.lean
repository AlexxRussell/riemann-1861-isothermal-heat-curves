module

public import Heat.Flows.FiniteCriterion

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Cyclic
open Snapshot FiniteHeat

variable {n d : ℕ} {G : Coeff n →ₗ[ℝ] Point} {A : Coeff n →L[ℝ] Coeff n}
    {v : Coeff n} {x : Point} {E : Point → Point → Prop} {B : Set Point}
    {ho : IsOpen B} {I : Set ℝ} {a b : Scalar} {u : ℝ → Scalar}


lemma polarize (h : ∀ z, G z ⨯₃ G (A z) = 0) (v w : Coeff n) :
    G v ⨯₃ G (A w) = G (A v) ⨯₃ G w := by
  have hh := h (v+w)
  rw [map_add,map_add,map_add,map_add,LinearMap.add_apply,map_add,map_add,
    h,h,zero_add,add_zero] at hh
  exact (eq_neg_of_add_eq_zero_left hh).trans (cross_anticomm _ _)

lemma slide (h : ∀ z, G z ⨯₃ G (A z) = 0) (v : Coeff n) (i : ℕ) :
    G v ⨯₃ G ((A^i) v) = G ((A^i) v) ⨯₃ G v := by
  have he (k : ℕ) (w : Coeff n) :
      G w ⨯₃ G ((A^k) v) = G ((A^k) w) ⨯₃ G v := by
    induction k generalizing w with
    | zero => simp
    | succ k ih =>
      have hh : (A^(k+1)) v = A ((A^k) v) := by rw [pow_succ']; rfl
      rw [hh,polarize h,ih,pow_succ]
      rfl
  exact he i v

lemma orbit_zero (h : ∀ z, G z ⨯₃ G (A z) = 0) (v : Coeff n) (i : ℕ) :
    G v ⨯₃ G ((A^i) v) = 0 := by
  have he := slide h v i
  rw [← cross_anticomm (G v)] at he
  funext j
  have hc := congrFun he j
  rw [Pi.neg_apply] at hc
  rw [Pi.zero_apply]
  linarith

end Cyclic
end Heat.Flows
