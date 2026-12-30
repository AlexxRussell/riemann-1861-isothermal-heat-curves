module

public import Heat.Helmholtz.LineTaylor

@[expose] public section

/-! The Jacobian determinant and its linearization in the spatial germ ring. -/

noncomputable section
namespace Heat.Helmholtz.Line
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs atPoint diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)


variable {p : Point} {a b c a' b' c' : germs p} {A B C : Scalar}
  {U V : Point → Point} {n : ℕ}

def grad (f : germs p) (i : Fin 3) := diff (axis i) f

def pack (h : AnalyticAt ℝ U p) (i : Fin 3) := atPoint (anaCoord h i)

lemma grad_at (ha : AnalyticAt ℝ A p) : grad (atPoint ha) = pack (anaGrad ha) := by
  funext i
  apply (eq_iff (anaD ha (axis i)) (anaCoord (anaGrad ha) i)).mpr
  exact ha.eventually_analyticAt.mono fun _ hy => Null.D_axis hy i

lemma cross_pack (hu : AnalyticAt ℝ U p) (hv : AnalyticAt ℝ V p) :
    pack hu ⨯₃ pack hv = pack (anaCross hu hv) := by
  funext i
  fin_cases i <;> rfl

lemma dot_pack (hu : AnalyticAt ℝ U p) (hv : AnalyticAt ℝ V p) :
    pack hu ⬝ᵥ pack hv = atPoint (anaDot hu hv) := by
  let A (i : Fin 3) := (anaCoord hu i).mul (anaCoord hv i)
  rw [dotProduct,Fin.sum_univ_three]
  apply (eq_iff (((A 0).add (A 1)).add (A 2)) (anaDot hu hv)).mpr
  filter_upwards with x
  simp [dot₃]

lemma rank_zero (ha : AnalyticAt ℝ A p) (hb : AnalyticAt ℝ B p) (hc : AnalyticAt ℝ C p)
    (hr : ∀ᶠ x in 𝓝 p, planeRank A B C x) :
    grad (atPoint hc) ⬝ᵥ (grad (atPoint ha) ⨯₃ grad (atPoint hb)) = 0 := by
  rw [grad_at,grad_at,grad_at,cross_pack,dot_pack,zero_iff]
  filter_upwards [hr] with x hx
  by_cases hh : regular A B x
  · obtain ⟨r,s,he⟩ := coefficients hx hh
    rw [he,add_dotProduct,smul_dotProduct,smul_dotProduct,dot_self_cross,dot_cross_self,
      smul_zero,smul_zero,zero_add]
  rw [not_not.mp hh,dotProduct_zero]

lemma grad_small (h : a'-a ∈ vanish p (n+1)) : small n (grad a' - grad a) := by
  intro i
  rw [Pi.sub_apply,grad,grad,← diff_sub]
  exact lower h _

lemma linearization (m l : germs p) (V : Fin 3 → germs p) (H : Fin 3 → germs p) :
    terms (tensor (row m l) V) (expand H) =
      (grad (H 2) - m • grad (H 0) - l • grad (H 1)) ⬝ᵥ V := by
  simp only [terms,Fintype.sum_prod_type,Fin.sum_univ_three,expand,tensor,row,
    Matrix.cons_val,grad,dotProduct,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

lemma grad_sub (a b : germs p) : grad (a-b) = grad a - grad b :=
  funext fun i => diff_sub (axis i) _ _

lemma taylor_terms (m l : germs p) (he : grad c = m • grad a + l • grad b)
    (hr : grad c' ⬝ᵥ (grad a' ⨯₃ grad b') = 0)
    (hx : a'-a ∈ vanish p (n+3)) (hy : b'-b ∈ vanish p (n+3))
    (hz : c'-c ∈ vanish p (n+3)) :
    terms (tensor (row m l) (grad a ⨯₃ grad b)) (expand ![a'-a,b'-b,c'-c]) ∈ vanish p (n+5) := by
  simp only [linearization,Matrix.cons_val,grad_sub]
  exact taylor (grad_small hx) (grad_small hy) (grad_small hz) he hr

end Heat.Helmholtz.Line
