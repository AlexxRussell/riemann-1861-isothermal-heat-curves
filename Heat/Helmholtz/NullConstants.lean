module

public import Heat.Helmholtz.NullField

@[expose] public section

/-! The constants are real and the horizontal sum of squares is anisotropic. -/

noncomputable section
namespace Heat.Helmholtz.Null
open Flows Real Matrix Set Filter
open scoped Topology ContDiff Matrix


variable {p : Point} {F G : Scalar}

abbrev X := @dir p (axis 0)
abbrev Y := @dir p (axis 1)
abbrev Z := @dir p (axis 2)

def germ (h : AnalyticAt ℝ F p) : Frac p := incl (atPoint h)

lemma germ_eq (h : AnalyticAt ℝ F p) (k : AnalyticAt ℝ G p) :
    germ h = germ k ↔ F =ᶠ[𝓝 p] G :=
  incl_inj.eq_iff.trans (eq_iff h k)

lemma germ_const (h : AnalyticAt ℝ F p) (t : ℝ) :
    germ h = C p t ↔ F =ᶠ[𝓝 p] fun _ => t :=
  germ_eq h analyticAt_const

lemma germ_zero (h : AnalyticAt ℝ F p) :
    germ h = 0 ↔ ∀ᶠ z in 𝓝 p, F z = 0 := by
  have h' := germ_const h 0
  rw [map_zero] at h'
  exact h'

lemma germ_ne (h : AnalyticAt ℝ F p) (hn : F p ≠ 0) : germ h ≠ 0 :=
  fun he => hn ((germ_zero h).mp he).self_of_nhds

lemma dir_germ (h : AnalyticAt ℝ F p) (v : Point) :
    dir v (germ h) = germ (anaD h v) := dir_incl v (atPoint h)

lemma germ_mul (h : AnalyticAt ℝ F p) (k : AnalyticAt ℝ G p) :
    germ h * germ k = germ (h.mul k) := (map_mul incl _ _).symm

lemma germ_add (h : AnalyticAt ℝ F p) (k : AnalyticAt ℝ G p) :
    germ h + germ k = germ (h.add k) := (map_add incl _ _).symm

lemma germ_sub (h : AnalyticAt ℝ F p) (k : AnalyticAt ℝ G p) :
    germ h - germ k = germ (h.sub k) := (map_sub incl _ _).symm

lemma germ_scale (t : ℝ) (h : AnalyticAt ℝ F p) :
    C p t * germ h = germ ((show AnalyticAt ℝ (fun _ : Point => t) p from analyticAt_const).mul h) :=
  germ_mul _ _

lemma sq_add_one_ne (f : Frac p) : f^2 + 1 ≠ 0 := by
  intro h
  obtain ⟨a,b,hb,hf⟩ := frac_rep f
  have h' : a*a + b*b = 0 := by
    apply incl_inj
    rw [map_add,map_mul,map_mul,map_zero,← hf]
    linear_combination (incl b)^2 * h
  obtain ⟨F,hF,rfl⟩ := rep a
  obtain ⟨G,hG,rfl⟩ := rep b
  apply hb
  apply (zero_iff hG).mpr
  filter_upwards [(zero_iff ((hF.mul hF).add (hG.mul hG))).mp h'] with y hy
  change F y * F y + G y * G y = 0 at hy
  nlinarith [sq_nonneg (F y)]

lemma sum_sq_ne {a b : Frac p} (h : a ≠ 0 ∨ b ≠ 0) : a^2 + b^2 ≠ 0 := by
  intro he
  rcases h with h|h
  · apply sq_add_one_ne (b/a)
    field_simp
    linear_combination he
  · apply sq_add_one_ne (a/b)
    field_simp
    linear_combination he

lemma constant {f : Frac p} (hx : X f = 0) (hy : Y f = 0) (hz : Z f = 0) :
    ∃ t : ℝ, f = C p t := by
  obtain ⟨a,b,hb,hf⟩ := frac_rep f
  obtain ⟨A,hA,rfl⟩ := rep a
  obtain ⟨B,hB,rfl⟩ := rep b
  have hw (i : Fin 3) : ∀ᶠ y in 𝓝 p, D (axis i) A y * B y = A y * D (axis i) B y := by
    have hi : dir (axis i) f = 0 := by fin_cases i <;> assumption
    have h := quotient_rule (axis i) hf
    rw [hi,zero_mul,zero_add] at h
    apply (eq_iff ((anaD hA (axis i)).mul hB) (hA.mul (anaD hB (axis i)))).mp
    apply incl_inj
    change incl (diff (axis i) (atPoint hA) * atPoint hB) =
      incl (atPoint hA * diff (axis i) (atPoint hB))
    rw [map_mul,map_mul,← h,← hf]
    ring
  obtain ⟨U,ho,hc,hp,hu⟩ := neighborhood_ball
    (hA.eventually_analyticAt.and (hB.eventually_analyticAt.and (eventually_all.mpr hw)))
  have hne : ∃ z ∈ U, B z ≠ 0 := by
    by_contra! hh
    exact hb ((zero_iff hB).mpr ((ho.eventually_mem hp).mono hh))
  obtain ⟨z,hz,hbz⟩ := hne
  let t := A z / B z
  have hn : ∀ᶠ y in 𝓝 z, A y / B y = t := by
    apply constant_germ (F := fun y => A y / B y)
    filter_upwards [ho.eventually_mem hz,(hu z hz).2.1.continuousAt.eventually_ne hbz] with y hy hn
    obtain ⟨ha,hb,he⟩ := hu _ hy
    have hk : AnalyticAt ℝ (fun u => A u / B u) y := ha.div hb hn
    refine ⟨hk,fun v => ?_⟩
    have hh : gradient (fun y => A y / B y) y = 0 := by
      ext i
      rw [Pi.zero_apply,← dot_axis (gradient (fun u => A u / B u) y) i,← D_grad (axis i) hk,D_div _ ha hb hn,he i,sub_self,zero_div]
    rw [D_grad v hk,hh,zero_dotProduct]
  have he : A =ᶠ[𝓝 z] fun y => t*B y := by
    filter_upwards [hn,(hu z hz).2.1.continuousAt.eventually_ne hbz] with y he hn
    exact (div_eq_iff hn).mp he
  have ha : AnalyticOnNhd ℝ A U := fun y hy => (hu _ hy).1
  have hk : AnalyticOnNhd ℝ (fun y => t*B y) U :=
    fun y hy => analyticAt_const.mul (hu _ hy).2.1
  have ee := ha.eqOn_of_preconnected_of_eventuallyEq hk hc hz he
  refine ⟨t,mul_right_cancel₀ (incl_ne.mpr hb) ?_⟩
  rw [hf]
  change germ hA = C p t * germ hB
  rw [germ_scale,germ_eq]
  exact (ho.eventually_mem hp).mono fun _ hy => ee hy

end Heat.Helmholtz.Null
