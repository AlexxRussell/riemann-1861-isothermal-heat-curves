module

public import Heat.Helmholtz.SymbolDetect
public import Mathlib.Topology.Germ
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.Analysis.Analytic.Order

@[expose] public section

/-! The spatial jet filtration is separated and compatible with products. -/

noncomputable section
namespace Heat.Helmholtz.Line
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs atPoint diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)


variable {p : Point} {F : Scalar} {f g : germs p} {m n : ℕ}

def evaluate (p : Point) : germs p →+* ℝ := Germ.valueRingHom.comp (germs p).subtype

@[simp] lemma evaluate_at (h : AnalyticAt ℝ F p) : evaluate p (atPoint h) = F p := rfl

@[simp] lemma evaluate_const (p : Point) (r : ℝ) : evaluate p (const p r) = r := rfl

@[simp] lemma diff_zero (v : Point) : diff v (0:germs p) = 0 := by
  simpa only [map_zero] using diff_const (p := p) v 0

def prolong (I : Ideal (germs p)) : Ideal (germs p) where
  carrier := {f | f ∈ I ∧ ∀ u, diff u f ∈ I}
  zero_mem' := ⟨I.zero_mem,fun _ => by rw [diff_zero]; exact I.zero_mem⟩
  add_mem' := by
    rintro f g ⟨hf,hd⟩ ⟨hg,he⟩
    exact ⟨I.add_mem hf hg,fun v => by rw [diff_add]; exact I.add_mem (hd v) (he v)⟩
  smul_mem' := by
    rintro c f ⟨hf,hd⟩
    change c*f ∈ I ∧ ∀ u, diff u (c*f) ∈ I
    exact ⟨I.mul_mem_left c hf,fun v => by
      rw [diff_mul]
      exact I.add_mem (I.mul_mem_left _ hf) (I.mul_mem_left _ (hd v))⟩

def vanish (p : Point) : ℕ → Ideal (germs p)
  | 0 => RingHom.ker (evaluate p)
  | n+1 => prolong (vanish p n)

lemma zero_jet : f ∈ vanish p 0 ↔ evaluate p f = 0 := Iff.rfl

lemma succ_jet : f ∈ vanish p (n+1) ↔ f ∈ vanish p n ∧ ∀ u, diff u f ∈ vanish p n := Iff.rfl

lemma lower (h : f ∈ vanish p (n+1)) (v : Point) : diff v f ∈ vanish p n :=
  (succ_jet.mp h).2 v

lemma down (h : f ∈ vanish p (n+1)) : f ∈ vanish p n := (succ_jet.mp h).1

lemma restrict (h : f ∈ vanish p n) (k : m ≤ n) : f ∈ vanish p m := by
  induction k with
  | refl => exact h
  | step _ ih => exact ih (down h)

lemma eval_zero (h : f ∈ vanish p n) : evaluate p f = 0 := zero_jet.mp (restrict h (Nat.zero_le _))

lemma next (h : evaluate p f = 0) (hh : ∀ v, diff v f ∈ vanish p n) : f ∈ vanish p (n+1) := by
  induction n with
  | zero => exact succ_jet.mpr ⟨zero_jet.mpr h,hh⟩
  | succ n ih => exact succ_jet.mpr ⟨ih (fun v => down (hh v)),hh⟩

lemma product_order (hf : f ∈ vanish p m) (hg : g ∈ vanish p n) :
    f*g ∈ vanish p (m+n+1) := by
  induction m using Nat.strong_induction_on generalizing f n g with
  | ind m ih =>
    induction n generalizing g with
    | zero =>
      apply next (by rw [map_mul,eval_zero hf,zero_mul])
      intro v
      rw [diff_mul]
      apply (vanish p _).add_mem
      · cases m with
        | zero => exact (vanish p 0).mul_mem_left _ hg
        | succ m => exact ih m (by omega) (lower hf v) hg
      exact (vanish p _).mul_mem_right _ hf
    | succ n ihn =>
      apply next (by rw [map_mul,eval_zero hf,zero_mul])
      intro v
      rw [diff_mul]
      apply (vanish p _).add_mem
      · cases m with
        | zero => simpa only [Nat.zero_add] using (vanish p _).mul_mem_left (diff v f) hg
        | succ m =>
          have he := ih m (by omega) (lower hf v) hg
          rwa [show m.succ+n.succ = m+n.succ+1 by omega]
      exact ihn (lower hg v)

def ray (p v : Point) (t : ℝ) := p + t • v

@[simp] lemma ray_zero (p v : Point) : ray p v 0 = p := by simp [ray]

lemma ray_derivative (p v : Point) (t : ℝ) : HasDerivAt (ray p v) v t := by
  have hh := ((hasDerivAt_id' t).smul_const v).const_add p
  rwa [one_smul] at hh

lemma ray_analytic (p v : Point) (t : ℝ) : AnalyticAt ℝ (ray p v) t := by
  unfold ray
  fun_prop

lemma on_ray (hF : AnalyticAt ℝ F p) (v : Point) {n : ℕ}
    (h : atPoint hF ∈ vanish p n) : iteratedDeriv n (F ∘ ray p v) 0 = 0 := by
  induction n generalizing F with
  | zero =>
    rw [iteratedDeriv_zero,Function.comp_apply,ray_zero]
    exact zero_jet.mp h
  | succ n ih =>
    have h₀ : Tendsto (ray p v) (𝓝 0) (𝓝 p) := by
      simpa using (ray_derivative p v 0).continuousAt.tendsto
    have he : deriv (F ∘ ray p v) =ᶠ[𝓝 0] (D v F) ∘ ray p v := by
      filter_upwards [h₀.eventually hF.eventually_analyticAt] with t ht
      exact (ht.differentiableAt.hasFDerivAt.comp_hasDerivAt t (ray_derivative p v t)).deriv
    rw [iteratedDeriv_succ',he.iteratedDeriv_eq n]
    exact ih (anaD hF v) (lower h v)

lemma near_ray (hF : AnalyticAt ℝ F p) (v : Point)
    (h : ∀ n, atPoint hF ∈ vanish p n) : ∀ᶠ t in 𝓝 (0 : ℝ), (F ∘ ray p v) t = 0 := by
  have hf : AnalyticAt ℝ (F ∘ ray p v) 0 :=
    (show AnalyticAt ℝ F (ray p v 0) by simpa).comp (ray_analytic _ _ _)
  rw [← analyticOrderAt_eq_top,ENat.eq_top_iff_forall_ge]
  intro n
  rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hf]
  exact fun i _ => on_ray hF v (h i)

theorem separated (f : Null.germs p) (h : ∀ n, f ∈ vanish p n) : f = 0 := by
  obtain ⟨F,hF,rfl⟩ := rep f
  obtain ⟨r,hr,ha⟩ := Metric.mem_nhds_iff.mp hF.eventually_analyticAt
  apply (Null.zero_iff hF).mpr
  filter_upwards [Metric.ball_mem_nhds p hr] with q hq
  let v := q-p
  have h₁ : ray p v 1 = q := by simp [ray,v]
  have ht : AnalyticOnNhd ℝ (F ∘ ray p v) (Icc 0 1) := by
    intro t htt
    have hm : ray p v t ∈ Metric.ball p r := by
      rw [ray,Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg htt.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) htt.2).trans_lt (by
        simpa [v,Metric.mem_ball,dist_eq_norm] using hq)
    exact (ha hm).comp (ray_analytic _ _ _)
  have hh := ht.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_Icc
    (left_mem_Icc.mpr zero_le_one) (near_ray hF v h) (right_mem_Icc.mpr zero_le_one)
  simpa only [Function.comp_apply,h₁,Pi.zero_apply] using hh

end Heat.Helmholtz.Line
