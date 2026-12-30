module

public import Heat.Helmholtz.Partition

@[expose] public section

/-! Directional differential calculus with fixed ambient vectors and a variable field. -/

noncomputable section
namespace Heat.Helmholtz
open Flows Real Matrix Set Filter MeasureTheory
open scoped Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {a b : Scalar} {x : Point} {A B : Point → Point} {f g : Point → E}

/-- Fixed ambient direction. -/
def D (u : Point) (f : Point → E) (x : Point) := fderiv ℝ f x u

/-- Transport by a vector field. -/
def adv (A : Point → Point) (f : Point → E) (x : Point) := D (A x) f x

lemma anaD (h : AnalyticAt ℝ f x) (u : Point) : AnalyticAt ℝ (D u f) x :=
  (h.fderiv.contDiffAt.clm_apply contDiffAt_const).analyticAt

lemma anaAdv (ha : AnalyticAt ℝ A x) (h : AnalyticAt ℝ f x) : AnalyticAt ℝ (adv A f) x :=
  (h.fderiv.contDiffAt.clm_apply ha.contDiffAt).analyticAt

omit [CompleteSpace E] in
lemma D_congr (u : Point) (h : f =ᶠ[𝓝 x] g) : D u f x = D u g x := by
  rw [D,D,h.fderiv_eq]

omit [CompleteSpace E] in
@[simp] lemma D_const (u x : Point) (v : E) : D u (fun _ => v) x = 0 := by
  simp [D]

@[simp] lemma D_id (u x : Point) : D u (fun x => x) x = u := by simp [D]

omit [CompleteSpace E] in
lemma D_vec_add (u v : Point) (f : Point → E) (x : Point) :
    D (u+v) f x = D u f x + D v f x := map_add _ _ _

omit [CompleteSpace E] in
lemma D_vec_smul (r : ℝ) (u : Point) (f : Point → E) (x : Point) :
    D (r • u) f x = r • D u f x := map_smul _ _ _

omit [CompleteSpace E] in
lemma D_line (u : Point) (h : AnalyticAt ℝ f x) :
    HasDerivAt (fun t : ℝ => f (x + t • u)) (D u f x) 0 := by
  have hd := ((hasDerivAt_id' (0:ℝ)).smul_const u).const_add x
  rw [one_smul] at hd
  have hf : DifferentiableAt ℝ f (x + (0:ℝ) • u) := by simpa using h.differentiableAt
  simpa only [Function.comp_def, zero_smul, add_zero, D] using
    hf.hasFDerivAt.comp_hasDerivAt 0 hd

omit [CompleteSpace E] in
lemma D_add (u : Point) (h : AnalyticAt ℝ f x) (k : AnalyticAt ℝ g x) :
    D u (fun p => f p + g p) x = D u f x + D u g x :=
  (D_line u (h.add k)).unique ((D_line u h).fun_add (D_line u k))

omit [CompleteSpace E] in
lemma D_sub (u : Point) (h : AnalyticAt ℝ f x) (k : AnalyticAt ℝ g x) :
    D u (fun p => f p - g p) x = D u f x - D u g x :=
  (D_line u (h.sub k)).unique ((D_line u h).fun_sub (D_line u k))

lemma D_mul (u : Point) (h : AnalyticAt ℝ a x) (k : AnalyticAt ℝ b x) :
    D u (fun p => a p * b p) x = D u a x * b x + a x * D u b x :=
  (D_line u (h.mul k)).unique (((D_line u h).fun_mul (D_line u k)).congr_deriv (by simp))

lemma D_div (u : Point) (h : AnalyticAt ℝ a x) (k : AnalyticAt ℝ b x) (hn : b x ≠ 0) :
    D u (fun p => a p / b p) x = (D u a x * b x - a x * D u b x) / b x ^ 2 :=
  (D_line u (h.div k hn)).unique
    (((D_line u h).fun_div (D_line u k) (by simpa)).congr_deriv (by simp))

omit [CompleteSpace E] in
lemma D_smul (u : Point) (h : AnalyticAt ℝ a x) (k : AnalyticAt ℝ f x) :
    D u (fun p => a p • f p) x = D u a x • f x + a x • D u f x :=
  (D_line u (h.smul k)).unique
    (((D_line u h).smul (D_line u k)).congr_deriv (by simp [add_comm]))

lemma D_coord (u : Point) (h : AnalyticAt ℝ A x) (i : Fin 3) :
    D u (fun p => A p i) x = D u A x i :=
  (D_line u (anaCoord h i)).unique (hasDerivAt_pi.mp (D_line u h) i)

lemma D_dot (u : Point) (h : AnalyticAt ℝ A x) (k : AnalyticAt ℝ B x) :
    D u (fun p => A p ⬝ᵥ B p) x = D u A x ⬝ᵥ B x + A x ⬝ᵥ D u B x := by
  have d := hasDerivAt_pi.mp (D_line u h)
  have e := hasDerivAt_pi.mp (D_line u k)
  apply (D_line u (anaDot h k)).unique
  simp only [dot₃]
  exact ((((d 0).fun_mul (e 0)).fun_add ((d 1).fun_mul (e 1))).fun_add
    ((d 2).fun_mul (e 2))).congr_deriv (by simp; ring)

lemma D_cross (u : Point) (h : AnalyticAt ℝ A x) (k : AnalyticAt ℝ B x) :
    D u (fun p => A p ⨯₃ B p) x = (D u A x ⨯₃ B x) + (A x ⨯₃ D u B x) := by
  have d := hasDerivAt_pi.mp (D_line u h)
  have e := hasDerivAt_pi.mp (D_line u k)
  apply (D_line u (anaCross h k)).unique
  rw [hasDerivAt_pi]
  intro i
  have aux (j k : Fin 3) := ((d j).fun_mul (e k)).fun_sub ((d k).fun_mul (e j))
  fin_cases i
  · exact (aux 1 2).congr_deriv (by simp [cross_apply]; ring)
  · exact (aux 2 0).congr_deriv (by simp [cross_apply]; ring)
  · exact (aux 0 1).congr_deriv (by simp [cross_apply]; ring)

lemma D_adv (u : Point) (h : AnalyticAt ℝ A x) (k : AnalyticAt ℝ f x) :
    D u (adv A f) x = D (D u A x) f x + fderiv ℝ (fderiv ℝ f) x u (A x) := by
  unfold adv D
  rw [fderiv_clm_apply k.fderiv.differentiableAt h.differentiableAt]
  rfl

lemma D_second (u v : Point) (h : AnalyticAt ℝ f x) :
    D u (D v f) x = fderiv ℝ (fderiv ℝ f) x u v := by
  have hd := D_adv u (A := fun _ => v) analyticAt_const h
  rw [D_const,show D 0 f x = 0 from map_zero _,zero_add] at hd
  exact hd

lemma D_comm (u v : Point) (h : AnalyticAt ℝ f x) :
    D u (D v f) x = D v (D u f) x := by
  rw [D_second u v h,D_second v u h]
  exact (h.contDiffAt (n := 2) |>.isSymmSndFDerivAt (by simp)).eq u v

lemma D_adv_comm (u : Point) (h : AnalyticAt ℝ A x) (k : AnalyticAt ℝ f x) :
    D u (adv A f) x = D (D u A x) f x + D (A x) (D u f) x := by
  rw [D_adv u h k, D_comm (A x) u k, D_second u _ k]

lemma D_grad (u : Point) (h : AnalyticAt ℝ a x) : D u a x = gradient a x ⬝ᵥ u :=
  derivative_dot h.differentiableAt u

lemma D_grad_symm (u v : Point) (h : AnalyticAt ℝ a x) :
    D u (gradient a) x ⬝ᵥ v = D v (gradient a) x ⬝ᵥ u := by
  have he (u v : Point) : D u (D v a) x = D u (gradient a) x ⬝ᵥ v := by
    have hh : D v a =ᶠ[𝓝 x] (fun y => gradient a y ⬝ᵥ v) :=
      h.eventually_analyticAt.mono fun _ hy => D_grad v hy
    rw [D_congr u hh,D_dot u (anaGrad h) (B := fun _ => v) analyticAt_const,
      D_const,dotProduct_zero,add_zero]
  rw [← he,← he,D_comm u v h]

omit [CompleteSpace E] in
lemma anaAdd (h : AnalyticAt ℝ f x) (k : AnalyticAt ℝ g x) :
    AnalyticAt ℝ (fun y => f y + g y) x := h.add k

omit [CompleteSpace E] in
lemma anaSub (h : AnalyticAt ℝ f x) (k : AnalyticAt ℝ g x) :
    AnalyticAt ℝ (fun y => f y - g y) x := h.sub k

omit [CompleteSpace E] in
lemma anaSmul (h : AnalyticAt ℝ a x) (k : AnalyticAt ℝ f x) :
    AnalyticAt ℝ (fun y => a y • f y) x := h.smul k

lemma anaMul (h : AnalyticAt ℝ a x) (k : AnalyticAt ℝ b x) :
    AnalyticAt ℝ (fun y => a y * b y) x := h.mul k

lemma anaDiv (h : AnalyticAt ℝ a x) (k : AnalyticAt ℝ b x) (hn : b x ≠ 0) :
    AnalyticAt ℝ (fun y => a y / b y) x := h.div k hn

lemma skew_dot (w u v : Point) : (w ⨯₃ u) ⬝ᵥ v = - ((w ⨯₃ v) ⬝ᵥ u) := by
  rw [dotProduct_comm, triple_product_permutation, ← cross_anticomm v u, dotProduct_neg,
    dotProduct_comm (w ⨯₃ v), triple_product_permutation u w v]

lemma cross_dot (w u v : Point) : (w ⨯₃ u) ⬝ᵥ v = w ⬝ᵥ (u ⨯₃ v) := by
  rw [dotProduct_comm, triple_product_permutation]

end Heat.Helmholtz
