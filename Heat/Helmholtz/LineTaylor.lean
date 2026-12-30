module

public import Heat.Helmholtz.LineSolve

@[expose] public section

/-! The exact quadratic remainder for the rank equation in a graph chart. -/

noncomputable section
namespace Heat.Helmholtz.Line
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs atPoint diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)


variable {p : Point} {n : ℕ} {X Y Z X' Y' Z' : Fin 3 → germs p} {a b : germs p}

def small (n : ℕ) (X : Fin 3 → germs p) := ∀ i, X i ∈ vanish p n

lemma small.add (hx : small n X) (hy : small n Y) : small n (X+Y) :=
  fun i => (vanish p n).add_mem (hx i) (hy i)

lemma small.sub (hx : small n X) (hy : small n Y) : small n (X-Y) :=
  fun i => (vanish p n).sub_mem (hx i) (hy i)

lemma small.smul (hx : small n X) (a : germs p) : small n (a • X) :=
  fun i => (vanish p n).mul_mem_left _ (hx i)

lemma small.cross (hx : small n X) (Y : Fin 3 → germs p) : small n (X ⨯₃ Y) := by
  intro i
  fin_cases i <;> simp only [cross_apply] <;>
    exact (vanish p n).sub_mem ((vanish p n).mul_mem_right _ (hx _))
      ((vanish p n).mul_mem_right _ (hx _))

lemma small.delta (hx : small n (X'-X)) (hy : small n (Y'-Y)) :
    small n ((X ⨯₃ Y) - (X' ⨯₃ Y')) := by
  have he : (X ⨯₃ Y) - (X' ⨯₃ Y') = ((Y'-Y) ⨯₃ X) - ((X'-X) ⨯₃ Y') := by
    rw [map_sub,map_sub,LinearMap.sub_apply,LinearMap.sub_apply,
      ← cross_anticomm X Y',← cross_anticomm X Y]
    abel
  rw [he]
  exact (hy.cross X).sub (hx.cross Y')

lemma small.dot (hx : small n X) (hy : small n Y) :
    X ⬝ᵥ Y ∈ vanish p (n+n+1) :=
  (vanish p _).sum_mem (fun i _ => product_order (hx i) (hy i))

lemma taylor_exact (hx : small n (X'-X)) (hy : small n (Y'-Y))
    (hz : small n (Z'-Z)) (he : Z = a • X + b • Y)
    (hr : Z' ⬝ᵥ (X' ⨯₃ Y') = 0) :
    ((Z'-Z) - a • (X'-X) - b • (Y'-Y)) ⬝ᵥ (X ⨯₃ Y) ∈ vanish p (n+n+1) := by
  have hs := ((hz.sub (hx.smul a)).sub (hy.smul b)).dot (hx.delta hy)
  have h₀ : ((Z'-Z) - a • (X'-X) - b • (Y'-Y)) ⬝ᵥ (X' ⨯₃ Y') = 0 := by
    rw [he,smul_sub,smul_sub]
    have h₁ : Z'-(a • X+b • Y)-(a • X'-a • X)-(b • Y'-b • Y) = Z'-a • X'-b • Y' := by abel
    rw [h₁,sub_dotProduct,sub_dotProduct,smul_dotProduct,smul_dotProduct,
      dot_self_cross,dot_cross_self,hr,smul_zero,smul_zero,sub_zero,sub_zero]
  rw [dotProduct_sub,h₀,sub_zero] at hs
  exact hs

lemma taylor (hx : small (n+2) (X'-X)) (hy : small (n+2) (Y'-Y))
    (hz : small (n+2) (Z'-Z)) (he : Z = a • X + b • Y)
    (hr : Z' ⬝ᵥ (X' ⨯₃ Y') = 0) :
    ((Z'-Z) - a • (X'-X) - b • (Y'-Y)) ⬝ᵥ (X ⨯₃ Y) ∈ vanish p (n+5) :=
  restrict (taylor_exact hx hy hz he hr) (by omega)

end Heat.Helmholtz.Line
