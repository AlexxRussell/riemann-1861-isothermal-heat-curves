module

public import Heat.Helmholtz.CubicIdentity
public import Heat.Helmholtz.CubicLift
public import Heat.Helmholtz.Inhabited

@[expose] public section

/-! The entire irreducible cubic family is generically of rank three
for every regular holomorphic profile and nonzero real shift. -/

noncomputable section
namespace Heat.Helmholtz.Hol.Cube
open Complex Set Filter Flows Matrix
open scoped ComplexConjugate
open scoped Topology ContDiff


variable {B : Set Point} {p : Point} {h : ℂ → ℂ} {c : ℝ}

lemma off_axes {P : ℂ → Prop} {z : ℂ} (he : ∀ᶠ w in 𝓝 z, P w) :
    ∃ w, P w ∧ w.re ≠ 0 ∧ w.im ≠ 0 := by
  by_contra! h
  have hh : AnalyticOnNhd ℝ (fun w : ℂ => w.re * w.im) univ :=
    fun w _ => (reCLM.analyticAt w).mul (imCLM.analyticAt w)
  have hz : (fun w : ℂ => w.re*w.im) =ᶠ[𝓝 z] 0 := by
    filter_upwards [he] with w hw
    by_cases ha : w.re = 0
    · simp [ha]
    simp [h w hw ha]
  have hf := hh.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_univ (mem_univ _) hz (mem_univ (1+I))
  simp at hf

theorem three_somewhere (ho : IsOpen B) (hp : p ∈ B) (hc : c ≠ 0)
    (ha : AnalyticAt ℂ h (proj p)) (hn : deriv h (proj p) ≠ 0) :
    ∃ x ∈ B, 3 ≤ arcRank (inputA h) (inputB c h) B x := by
  obtain ⟨l,hl,hb⟩ := inverse_branch ha hn
  by_contra! hr
  have hq : ContinuousAt (fun z => point (l z) (p 2)) (h (proj p)) :=
    point_cont hb.self_of_nhds.1.continuousAt continuousAt_const
  have hx : ∀ᶠ z in 𝓝 (h (proj p)), point (l z) (p 2) ∈ B :=
    hq.eventually (ho.eventually_mem (by simpa [hl]))
  obtain ⟨z,hz,h₁,h₂⟩ := off_axes (eventually_eventually_nhds.mpr (hb.and hx))
  apply no_cube_wave hc h₁ h₂ hz.self_of_nhds.1.1.deriv hz.self_of_nhds.1.nonzero
  filter_upwards [eventually_eventually_nhds.mpr hz,continuous_im.continuousAt.eventually_ne h₂]
    with w hw hw'
  have ht := hw.self_of_nhds.2
  exact wave_from_cube_rank ho ht hc hw' (hw.mono fun _ h => h.1)
    (Nat.le_of_lt_succ (hr _ ht))

lemma relation_grad {a b : Scalar} (ha : DifferentiableAt ℝ a p)
    (hb : DifferentiableAt ℝ b p) :
    gradient (fun y => relation (a y) (b y)) p =
      (2*b p - 4*(a p)^2) • gradient a p + (2*a p) • gradient b p := by
  funext i
  have h := partial_at' ha i
  have he := (((h.const_mul 2).fun_mul (partial_at' hb i)).fun_sub
    ((h.fun_pow 3).const_mul (4/3))).deriv
  simp only [Function.update_eq_self] at he
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,gradient]
  unfold relation coordinate
  rw [he]
  unfold coordinate
  norm_num
  ring

theorem triple (hc : c ≠ 0) (ha : ∀ x ∈ B, AnalyticAt ℂ h (proj x))
    (hn : ∀ x ∈ B, deriv h (proj x) ≠ 0) :
    Triple B (inputA h) (inputB c h) (outC c h) 1 4 9 := by
  refine ⟨by norm_num,?_,?_,?_,?_⟩
  · simpa only [one_pow] using! mode_eigen reCLM 1 ha
  · have hb := mode_eigen reCLM 2 (fun x hx => second_analytic c (ha x hx))
    rwa [show (2:ℝ)^2 = 4 by norm_num] at hb
  · rw [third_formula,show (9 : ℝ) = 3^2 by norm_num]
    apply mode_eigen
    intro x hx
    have he := ha x hx
    fun_prop
  intro x hx
  exact plane_of_regular (submersion hc (ha x hx) (hn x hx))
    (relation_grad (mode_analytic reCLM 1 (ha x hx)).differentiableAt
      (mode_analytic reCLM 2 (second_analytic c (ha x hx))).differentiableAt)

lemma relation_independent {a b : Scalar} (ho : IsOpen B) (hp : p ∈ B)
    (ha : ∀ x ∈ B, ContDiffAt ℝ 2 a x) (hb : ∀ x ∈ B, ContDiffAt ℝ 2 b x)
    (hr : ∀ x ∈ B, regular a b x) :
    Varying B a b (fun x => relation (a x) (b x)) ∧
    IndependentPairs B a b (fun x => relation (a x) (b x)) := by
  let f := fun x => relation (a x) (b x)
  have hv := regular_varies ho hp (hr p hp)
  have hv' := regular_varies ho hp (regular_swap (hr p hp))
  have e : ∃ x ∈ B, a x ≠ 0 := by
    by_contra! h
    exact hv ⟨0,h⟩
  have e' : ∃ y ∈ B, 2*b y - 4*(a y)^2 ≠ 0 := by
    by_contra! h
    have hh := identity ho hp (ha _ hp) (hb _ hp) (hr _ hp)
      (F:=fun u v => 2*v - 4*u^2) (by intro; apply ContDiffAt.analyticAt; fun_prop) h 0 1
    norm_num at hh
  obtain ⟨x,hx,ex⟩ := e
  obtain ⟨y,hy,ey⟩ := e'
  have hg (x : Point) (hx : x ∈ B) := relation_grad ((ha x hx).differentiableAt (by decide))
    ((hb x hx).differentiableAt (by decide))
  have e₁ : regular b f y := by
    unfold regular f
    rw [hg y hy,map_add,map_smul,map_smul,cross_self,smul_zero,add_zero]
    exact smul_ne_zero ey (regular_swap (hr y hy))
  have e₂ : regular f a x := by
    apply regular_swap
    unfold regular f
    rw [hg x hx,map_add,map_smul,map_smul,cross_self,smul_zero,zero_add]
    exact smul_ne_zero (mul_ne_zero (by norm_num) ex) (hr x hx)
  exact ⟨⟨hv,hv',regular_varies ho hx e₂⟩,⟨p,hp,hr p hp⟩,⟨y,hy,e₁⟩,⟨x,hx,e₂⟩⟩

theorem cubic_class (ho : IsOpen B) (hb : IsPreconnected B) (he : B.Nonempty)
    (hc : c ≠ 0) (ha : ∀ x ∈ B, AnalyticAt ℂ h (proj x))
    (hn : ∀ x ∈ B, deriv h (proj x) ≠ 0) :
    Triple B (inputA h) (inputB c h) (outC c h) 1 4 9 ∧
    Belongs B (inputA h) (inputB c h) (outC c h) .three ∧
    NoQuadric B (inputA h) (inputB c h) (outC c h) := by
  obtain ⟨p,hp⟩ := he
  have ht := triple hc ha hn
  have hr := fun x hx => submersion hc (ha x hx) (hn x hx)
  have h₁ (x : Point) (hx : x ∈ B) := ht.first.1.contDiffAt (ho.mem_nhds hx)
  have h₂ (x : Point) (hx : x ∈ B) := ht.second.1.contDiffAt (ho.mem_nhds hx)
  obtain ⟨hv,hi⟩ := relation_independent ho hp h₁ h₂ hr
  refine ⟨ht,⟨hv,hi,le_antisymm (nonconstant_bound ht ho hb hv) ?_⟩,
    excludes_quadric ho hp (h₁ _ hp) (h₂ _ hp) (hr _ hp)⟩
  obtain ⟨x,hx,hh⟩ := three_somewhere ho hp hc (ha p hp) (hn p hp)
  exact hh.trans (rank_bound ht ho hx (hr x hx))

end Heat.Helmholtz.Hol.Cube
