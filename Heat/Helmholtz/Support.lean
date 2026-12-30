module

public import Heat.Helmholtz.Offset

@[expose] public section

/-! From a single isoparametric germ to a global plane, cylindrical or spherical
symmetry. A forbidden axis or centre would force simultaneous critical points. -/

noncomputable section
namespace Heat.Helmholtz
open Flows Real Matrix Set Filter MeasureTheory
open scoped Topology ContDiff

inductive Support where
  | plane (d : Point)
  | radial (o d : Point)

def Support.Valid : Support → Prop
  | .plane d => d ⬝ᵥ d = 1
  | .radial _ d => AxisDir d

def Support.field : Support → Point → Point
  | .plane d => fun _ => d
  | .radial o d => fun x => proj d (x-o)

def Support.aligns (A : Support) (f : Scalar) (x : Point) :=
  A.field x ⨯₃ gradient f x = 0

variable {a b c : Scalar} {x u d o : Point} {A : Support} {B : Set Point}
  {μ₁ μ₂ μ₃ : ℝ}

lemma Support.analytic (A : Support) (x : Point) : AnalyticAt ℝ A.field x := by
  cases A with
  | plane d => exact analyticAt_const
  | radial o d =>
    have ho : AnalyticAt ℝ (fun _ : Point => o) x := analyticAt_const
    have hi : AnalyticAt ℝ (fun y : Point => y-o) x := anaSub analyticAt_id ho
    exact (anaProj d (x-o)).comp (f := fun y : Point => y-o) (x := x) hi

lemma Support.deriv_radial (o d u x : Point) :
    D u (Support.radial o d).field x = proj d u := by
  have he : (Support.radial o d).field = fun y => proj d y - proj d o :=
    funext fun _ => proj_sub d _ o
  rw [he,D_sub u (anaProj d x) (g := fun _ => proj d o) analyticAt_const,D_const,D_proj,sub_zero]

theorem Sheet.standard_germ (h : Sheet a x) (ho : IsOpen B) (hx : x ∈ B) :
    ∃ y ∈ B, Sheet a y ∧ ∃ A : Support, A.Valid ∧
      ∀ᶠ z in 𝓝 y, ∃ r : ℝ, gradient a z = r • A.field z := by
  obtain ⟨U,hu,_,hx',hs⟩ := neighborhood_ball ((ho.eventually_mem hx).and h.near)
  by_cases hg : ∃ y ∈ U, gap a y ≠ 0
  · obtain ⟨y,hy,hy'⟩ := hg
    obtain ⟨_,_,hf⟩ := (hs y hy).2.principal_fields hy'
    obtain ⟨d,hd⟩ := hf.cylinder_patch
    obtain ⟨o,hdo,he⟩ := curved_germ hd
    exact ⟨y,(hs y hy).1,(hs y hy).2,.radial o d,hdo,he⟩
  push Not at hg
  by_cases hm : ∃ y ∈ U, mean a y ≠ 0
  · obtain ⟨y,hy,hy'⟩ := hm
    have hh : ∀ᶠ z in 𝓝 y, Curved a (halfMean a) 0 z := by
      filter_upwards [hu.mem_nhds hy,(hs y hy).2.mean_basic.ana.continuousAt.eventually_ne hy']
        with z hz hz'
      exact (hs z hz).2.spherical (hg z hz) hz'
    obtain ⟨o,hdo,he⟩ := curved_germ hh
    exact ⟨y,(hs y hy).1,(hs y hy).2,.radial o 0,hdo,he⟩
  push Not at hm
  obtain ⟨d,hd,he⟩ := planar_germ h ((hu.eventually_mem hx').mono hg) ((hu.eventually_mem hx').mono hm)
  exact ⟨x,hx,h,.plane d,hd,he⟩

lemma Support.extend (A : Support) (hc : IsPreconnected B) (hx : x ∈ B)
    (ha : AnalyticOnNhd ℝ a B) (h : ∀ᶠ y in 𝓝 x, A.aligns a y) :
    ∀ y ∈ B, A.aligns a y := by
  have he : AnalyticOnNhd ℝ (fun z => A.field z ⨯₃ gradient a z) B :=
    fun z hz => anaCross (A.analytic _) (anaGrad (ha z hz))
  exact fun _ hy => he.eqOn_zero_of_preconnected_of_eventuallyEq_zero hc hx h hy

lemma proj_characterizes (hd : AxisDir d) (h : ∀ w, proj d w ⨯₃ u = 0) : u = 0 := by
  rcases hd with hd|hd
  · by_contra hn
    have hu := unit_normalize hn
    obtain ⟨v,w,F⟩ := Frame3.exists hu
    have hh : v ⨯₃ u = 0 := by simpa [proj,hd] using h v
    have he : v ⨯₃ normalize u = 0 := by rw [normalize,map_smul,hh,smul_zero]
    have hz := cross_dot_cross v (normalize u) v (normalize u)
    rw [he,zero_dotProduct,F.uu,F.nn,F.un,one_mul,zero_mul,sub_zero] at hz
    exact zero_ne_one hz
  obtain ⟨v,w,F⟩ := Frame3.exists hd
  have hv := h v
  have hw := h w
  rw [proj_of_perp F.un] at hv
  rw [proj_of_perp F.vn] at hw
  obtain ⟨r,hr⟩ := parallel hv (by intro hz; simpa [hz] using F.uu)
  rw [hr,map_smul,← cross_anticomm v w,F.oriented,smul_eq_zero] at hw
  have hz := hw.resolve_right (neg_ne_zero.mpr (by intro h'; simp [h'] at hd))
  rw [hr,hz,zero_smul]

lemma Support.critical (hv : A.Valid) (ha : AnalyticAt ℝ a x)
    (hh : ∀ᶠ y in 𝓝 x, A.aligns a y) (hz : A.field x = 0) : gradient a x = 0 := by
  cases A with
  | plane d =>
    change d = 0 at hz
    change d ⬝ᵥ d = 1 at hv
    simp [hz] at hv
  | radial o d =>
    let A := Support.radial o d
    apply proj_characterizes (d := d) hv
    intro u
    have he : (fun y => A.field y ⨯₃ gradient a y) =ᶠ[𝓝 x] fun _ => 0 := hh
    have hd := D_congr u he
    rw [D_cross u (A.analytic x) (anaGrad ha),D_const,hz,map_zero,LinearMap.zero_apply,
      add_zero,deriv_radial] at hd
    exact hd

lemma no_shared_critical (h : planeRank a b c x) (ha : gradient a x = 0)
    (hb : gradient b x = 0) : False := by
  have hh := one_regular h
  simp [regular,ha,hb] at hh

structure Alignment (B : Set Point) (a b : Scalar) (A : Support) : Prop where
  valid : A.Valid
  regular : ∀ x ∈ B, A.field x ≠ 0
  left : ∀ x ∈ B, A.aligns a x
  right : ∀ x ∈ B, A.aligns b x

theorem global_alignment (h : Triple B a b c μ₁ μ₂ μ₃) (ho : IsOpen B)
    (hc : IsPreconnected B) (hn : B.Nonempty) (hv : Varying B a b c) (hd : ¬ Active B a b) :
    ∃ A : Support, Alignment B a b A := by
  obtain ⟨x,hx,hr,hs⟩ := transnormal_patch h ho hc hn hv hd
  obtain ⟨y,hy,hy',A,hA,hg⟩ := (sheet_of_eigen h.first ho hx hr hs).standard_germ ho hx
  have ha := Reg.eigen_analytic ho h.first
  have hb := Reg.eigen_analytic ho h.second
  have hal : ∀ y ∈ B, A.aligns a y := by
    apply A.extend hc hy ha
    filter_upwards [hg] with z hz
    obtain ⟨r,hr⟩ := hz
    rw [Support.aligns,hr,map_smul,cross_self,smul_zero]
  have hbl : ∀ y ∈ B, A.aligns b y := by
    apply A.extend hc hy hb
    have he := dependent_basic ho hy hy'.ana (hb _ hy) hy'.regular hd
    filter_upwards [he.grad_near hy'.ana hy'.regular,ho.mem_nhds hy] with z hz hz'
    rw [Support.aligns,hz,map_smul,show A.field z ⨯₃ gradient a z = 0 from hal z hz',smul_zero]
  refine ⟨A,hA,?_,hal,hbl⟩
  intro z hz hz'
  exact no_shared_critical (h.rank z hz)
    (Support.critical hA (ha _ hz) ((ho.eventually_mem hz).mono hal) hz')
    (Support.critical hA (hb _ hz) ((ho.eventually_mem hz).mono hbl) hz')

end Heat.Helmholtz
