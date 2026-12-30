module

public import Heat.Flows.Calculus
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.Deriv.Prod

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


abbrev Labels := Fin 2 → ℝ

def pair (a b : Scalar) (p : Point) : Labels := ![a p,b p]

abbrev Hess (F : Labels → ℝ) (q : Labels) := fderiv ℝ (fderiv ℝ F) q

def e₁ : Labels := ![1,0]
def e₂ : Labels := ![0,1]

def normal (F : Labels → ℝ) (q : Labels) : Point :=
  ![Hess F q e₁ e₁, Hess F q e₁ e₂ + Hess F q e₂ e₁, Hess F q e₂ e₂]

def drift (a b : Scalar) (p : Point) := pair (laplacian a) (laplacian b) p

def basicOn (s : Set Point) {V : Type*} (f : Point → V) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, f x = f y

theorem labels_decomp (x : Labels) : x = x 0 • e₁ + x 1 • e₂ := by
  funext i
  fin_cases i <;> simp [e₁,e₂]

lemma linear_eval (L : Labels →L[ℝ] ℝ) (u v : ℝ) :
    L ![u,v] = u * L e₁ + v * L e₂ := by
  have h : (![u,v] : Labels) = u • e₁ + v • e₂ := labels_decomp _
  rw [h,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]

lemma hess_eval (F : Labels → ℝ) (q : Labels) (u v : ℝ) :
    Hess F q ![u,v] ![u,v] = normal F q 0 * (u*u) + normal F q 1 * (u*v) +
      normal F q 2 * (v*v) := by
  have h : (![u,v] : Labels) = u • e₁ + v • e₂ := labels_decomp _
  rw [h]
  simp [normal,map_add,map_smul]
  ring

variable {a b : Scalar} {F : Labels → ℝ} {p : Point}

lemma partial_at (ha : DifferentiableAt ℝ a p) (i : Fin 3) :
    HasDerivAt (fun t => a (Function.update p i t))
      ((fderiv ℝ a p) (Pi.single i 1)) (p i) := by
  have h : DifferentiableAt ℝ a (Function.update p i (p i)) := by simpa
  have hd := h.hasFDerivAt.comp_hasDerivAt (p i) (hasDerivAt_update p i (p i))
  simpa only [Function.update_eq_self,Function.comp_def] using hd

lemma partial_at' (ha : DifferentiableAt ℝ a p) (i : Fin 3) :
    HasDerivAt (fun t => a (Function.update p i t)) (coordinate i a p) (p i) :=
  (partial_at ha i).congr_deriv (partial_at ha i).deriv.symm

lemma partial_at_diff (ha : ContDiffAt ℝ 2 a p) (i : Fin 3) :
    DifferentiableAt ℝ (coordinate i a) p := by
  have hd : ContDiffAt ℝ 1 (fun x => fderiv ℝ a x (Pi.single i 1)) p :=
    (ha.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply contDiffAt_const
  apply (hd.differentiableAt (by decide)).congr_of_eventuallyEq
  filter_upwards [ha.eventually (by decide)] with x hx
  exact (partial_at (hx.differentiableAt (by decide)) i).deriv

lemma pair_line (ha : DifferentiableAt ℝ a p) (hb : DifferentiableAt ℝ b p) (i : Fin 3) :
    HasDerivAt (fun t => pair a b (Function.update p i t))
      (pair (coordinate i a) (coordinate i b) p) (p i) := by
  rw [hasDerivAt_pi]
  intro k
  fin_cases k
  · exact partial_at' ha i
  · exact partial_at' hb i

theorem first_chain (ha : DifferentiableAt ℝ a p) (hb : DifferentiableAt ℝ b p)
    (hF : DifferentiableAt ℝ F (pair a b p)) (i : Fin 3) :
    coordinate i (F ∘ pair a b) p =
      fderiv ℝ F (pair a b p) (pair (coordinate i a) (coordinate i b) p) := by
  have h : DifferentiableAt ℝ F (pair a b (Function.update p i (p i))) := by simpa
  have hd := h.hasFDerivAt.comp_hasDerivAt (p i) (pair_line ha hb i)
  simpa only [Function.update_eq_self,Function.comp_def,coordinate] using hd.deriv

theorem grad_chain (ha : DifferentiableAt ℝ a p) (hb : DifferentiableAt ℝ b p)
    (hF : DifferentiableAt ℝ F (pair a b p)) :
    gradient (F ∘ pair a b) p =
      fderiv ℝ F (pair a b p) e₁ • gradient a p +
      fderiv ℝ F (pair a b p) e₂ • gradient b p := by
  funext i
  simp only [gradient,first_chain ha hb hF,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  simp only [pair,linear_eval]
  ring

lemma pair_continuous (ha : ContinuousAt a p) (hb : ContinuousAt b p) :
    ContinuousAt (pair a b) p := by
  apply continuousAt_pi.mpr
  intro i
  fin_cases i
  · exact ha
  · exact hb

set_option maxHeartbeats 600000 in
theorem second_chain (ha : ContDiffAt ℝ 2 a p) (hb : ContDiffAt ℝ 2 b p)
    (hF : ContDiffAt ℝ 2 F (pair a b p)) (i : Fin 3) :
    coordinate i (coordinate i (F ∘ pair a b)) p =
      Hess F (pair a b p) (pair (coordinate i a) (coordinate i b) p)
        (pair (coordinate i a) (coordinate i b) p) +
      fderiv ℝ F (pair a b p)
        (pair (coordinate i (coordinate i a)) (coordinate i (coordinate i b)) p) := by
  have hd : DifferentiableAt ℝ (fderiv ℝ F) (pair a b p) :=
    (hF.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt (by decide)
  have H : DifferentiableAt ℝ (fderiv ℝ F) (pair a b (Function.update p i (p i))) := by
    simpa only [Function.update_eq_self] using hd
  have h₁ := pair_line (ha.differentiableAt (by decide)) (hb.differentiableAt (by decide)) i
  have h₂ := pair_line (partial_at_diff ha i) (partial_at_diff hb i) i
  have h₃ := (H.hasFDerivAt.comp_hasDerivAt (p i) h₁).clm_apply h₂
  simp only [Function.comp_def, Function.update_eq_self] at h₃
  apply coordinate_of_deriv
  have hc := (pair_continuous ha.continuousAt hb.continuousAt).tendsto
  have ht : Tendsto (Function.update p i) (𝓝 (p i)) (𝓝 p) := by
    simpa only [Function.update_eq_self] using
      (hasDerivAt_update p i (p i)).continuousAt.tendsto
  have hh : ∀ᶠ x in 𝓝 p, coordinate i (F ∘ pair a b) x =
      fderiv ℝ F (pair a b x) (pair (coordinate i a) (coordinate i b) x) := by
    filter_upwards [ha.eventually (by decide),hb.eventually (by decide),
      hc.eventually (hF.eventually (by decide))] with x hx hy hq
    exact first_chain (hx.differentiableAt (by decide)) (hy.differentiableAt (by decide))
      (hq.differentiableAt (by decide)) i
  exact h₃.congr_of_eventuallyEq (ht.eventually hh)

/-- The reduced Laplacian. The normal stores the sum of both mixed
partials, so its ordinary dot product is the Frobenius pairing. -/
theorem lap_chain (ha : ContDiffAt ℝ 2 a p) (hb : ContDiffAt ℝ 2 b p)
    (hF : ContDiffAt ℝ 2 F (pair a b p)) :
    laplacian (F ∘ pair a b) p =
      normal F (pair a b p) ⬝ᵥ gram a b p + fderiv ℝ F (pair a b p) (drift a b p) := by
  simp only [laplacian,Pi.add_apply,second_chain ha hb hF,gram,dot₃,gradient,drift]
  simp only [pair,hess_eval,Matrix.cons_val]
  simp only [linear_eval,Pi.add_apply]
  ring

theorem hess_zero_iff {q : Labels} (hF : ContDiffAt ℝ 2 F q) :
    normal F q = 0 ↔ Hess F q = 0 := by
  constructor
  · intro h
    have sym := (hF.isSymmSndFDerivAt (by simp)).eq e₁ e₂
    have h₁ : Hess F q e₁ e₁ = 0 := congrFun h 0
    have h₂ : Hess F q e₁ e₂ + Hess F q e₂ e₁ = 0 := congrFun h 1
    have h₃ : Hess F q e₂ e₂ = 0 := congrFun h 2
    change Hess F q e₁ e₂ = Hess F q e₂ e₁ at sym
    have h₁₂ : Hess F q e₁ e₂ = 0 := by linarith
    have h₂₁ : Hess F q e₂ e₁ = 0 := by linarith
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro v
    rw [labels_decomp u,labels_decomp v]
    simp [map_add,map_smul,h₁,h₃,h₁₂,h₂₁]
  · intro h
    funext i
    fin_cases i <;> simp [normal,h]

/-- Rank four forces the spatial Hessian to vanish at the common label of
any set on which both the label drift and the Laplacian of the pullback are basic. -/
theorem hess_zero_of_rank_four {s : Set Point} (hp : p ∈ s)
    (ha : ∀ x ∈ s, ContDiffAt ℝ 2 a x) (hb : ∀ x ∈ s, ContDiffAt ℝ 2 b x)
    (hF : ContDiffAt ℝ 2 F (pair a b p))
    (hq : basicOn s (pair a b)) (hd : basicOn s (drift a b))
    (hu : basicOn s (laplacian (F ∘ pair a b))) (hr : rankOn a b s = 4) :
    Hess F (pair a b p) = 0 := by
  apply (hess_zero_iff hF).mp
  apply (rankOn_four_iff hp).mp hr
  intro x hx
  have hfx : ContDiffAt ℝ 2 F (pair a b x) := by rwa [hq x hx p hp]
  have hh := hu x hx p hp
  rw [lap_chain (ha x hx) (hb x hx) hfx,lap_chain (ha p hp) (hb p hp) hF,
    hq x hx p hp,hd x hx p hp] at hh
  exact add_right_cancel hh

end Heat.Flows
