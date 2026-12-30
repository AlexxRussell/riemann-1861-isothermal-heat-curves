module

public import Heat.Flows.ParabolicSupportGlobal

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Moving.Spatial.Parabolic
open Heat.Helmholtz Transnormal Quadratic Vertical Transnormal.Surface Transnormal.RadialModes

private lemma Z_eq_dot_val {f g φ : Scalar} {x : Point} (hφ : AnalyticAt ℝ φ x) :
    Z f g φ x = Heat.Helmholtz.tangent f g x ⬝ᵥ gradient φ x := by
  change D (Heat.Helmholtz.tangent f g x) φ x = _
  rw [D_grad _ hφ, dotProduct_comm]

private lemma lap_plane_safe {d : Point} (hd : d ⬝ᵥ d = 1) (y : Point) :
    laplacian (height d) y = 0 := by
  have hne : (Support.plane d).field y ≠ 0 := fun h0 => by
    change d = 0 at h0; simp [h0] at hd
  have he : gradient (height d) = fun _ : Point => d := by
    funext x
    rw [← Vertical.plane_eq d]
    exact Support.grad_plane d 0 x
  have hana : AnalyticAt ℝ (height d) y := by
    rw [← Vertical.plane_eq d]
    exact Support.anaDist hne 0
  rw [← divergence_grad hana, he]
  simp [divergence, D_const]

/-- Global Case A canonical transnormal coordinate and uniform geometric type
(`thm:rank1-global` Case A): on any connected Regime I rank-one system on `B`
whose points are everywhere transnormal, a single valid support `A₀` governs
every point of `B`, its canonical unit-speed distance `A₀.dist 0` is globally
analytic, unit-gradient, aligned, basic on connected arcs of `(a, b)`, and
satisfies the exact Euclidean Laplacian law (`0`, `1/r₀`, or `2/r₀`), and
every point admits a local orthogonal chart realizing the *same* global
`A₀` (plane, sphere, or cylinder). -/
theorem parabolic_global_caseA {B : Set Point} {I : Set ℝ} {a b : Scalar}
    {u : ℝ → Scalar}
    (hsys : Snapshot.System B I a b u) (hi : IsPreconnected I)
    (hm : ∀ x ∈ B, arcRank a b B x = 2)
    (hreg1 : Snapshot.Regime.I.holds a b B) (hB : B.Nonempty)
    (htrans : ∀ p ∈ B, TransnormalPoint B I u p) :
    (∃ d : Point, d ⬝ᵥ d = 1 ∧
      AnalyticOnNhd ℝ (height d) B ∧
      (∀ y ∈ B, gradient (height d) y = d) ∧
      (∀ y ∈ B, laplacian (height d) y = 0) ∧
      basicOnArcs a b B (height d) ∧
      ∀ p ∈ B, ∃ (δ : ℝ) (r s : Scalar) (A' : Labels → Point) (W' V' : Labels → Labels)
          (F : ℝ → ℝ),
        0 < δ ∧ ball p δ ⊆ B ∧
        LineChart (ball p δ) r s A' vertical W' V' ∧
        (∀ y ∈ ball p δ, gradient r y ⬝ᵥ gradient s y = 0) ∧
        Snapshot.System (ball p δ) I r s u ∧
        Form (ball p δ) r (.plane d) F ∧
        Planar (ball p δ) d s) ∨
    (∃ o : Point, o ∉ B ∧
      AnalyticOnNhd ℝ (radius o) B ∧
      (∀ y ∈ B, gradient (radius o) y ⬝ᵥ gradient (radius o) y = 1) ∧
      (∀ y ∈ B, laplacian (radius o) y = 2 / radius o y) ∧
      basicOnArcs a b B (radius o) ∧
      ∀ p ∈ B, ∃ (δ : ℝ) (r s : Scalar) (A' : Labels → Point) (W' V' : Labels → Labels)
          (F : ℝ → ℝ),
        0 < δ ∧ ball p δ ⊆ B ∧
        LineChart (ball p δ) r s A' vertical W' V' ∧
        (∀ y ∈ ball p δ, gradient r y ⬝ᵥ gradient s y = 0) ∧
        Snapshot.System (ball p δ) I r s u ∧
        Form (ball p δ) r (.radial o 0) F ∧
        Spherical (ball p δ) o s) ∨
    (∃ o d : Point, d ⬝ᵥ d = 1 ∧
      (∀ y ∈ B, proj d (y - o) ≠ 0) ∧
      AnalyticOnNhd ℝ ((Support.radial o d).dist 0) B ∧
      (∀ y ∈ B, gradient ((Support.radial o d).dist 0) y ⬝ᵥ
        gradient ((Support.radial o d).dist 0) y = 1) ∧
      (∀ y ∈ B, laplacian ((Support.radial o d).dist 0) y =
        1 / (Support.radial o d).dist 0 y) ∧
      basicOnArcs a b B ((Support.radial o d).dist 0) ∧
      ∀ p ∈ B, ∃ (δ : ℝ) (r s : Scalar) (A' : Labels → Point) (W' V' : Labels → Labels)
          (F : ℝ → ℝ),
        0 < δ ∧ ball p δ ⊆ B ∧
        LineChart (ball p δ) r s A' vertical W' V' ∧
        (∀ y ∈ ball p δ, gradient r y ⬝ᵥ gradient s y = 0) ∧
        Snapshot.System (ball p δ) I r s u ∧
        Form (ball p δ) r (.radial o d) F ∧
        Cylindrical p δ o d s) := by
  obtain ⟨A₀,hv₀,hn₀,hloc⟩ := parabolic_global_support hsys hi hm hreg1 hB htrans
  have hdist_ana : AnalyticOnNhd ℝ (A₀.dist 0) B := fun y hy =>
    Support.anaDist (hn₀ y hy) 0
  have hdist_unit (y : Point) (hy : y ∈ B) :
      gradient (A₀.dist 0) y ⬝ᵥ gradient (A₀.dist 0) y = 1 :=
    Support.unit_grad hv₀ (hn₀ y hy) 0
  have hdist_bas : basicOnArcs a b B (A₀.dist 0) := by
    intro q hq x hx y hy
    let A : Set Point := arc a b B q
    have hstep {z : Point} (hz : z ∈ A) :
        ∀ᶠ w in 𝓝 z, w ∈ A → A₀.dist 0 w = A₀.dist 0 z := by
      have hzB : z ∈ B := (on_arc hz).1
      obtain ⟨δ,r,s,A',W',V',F,hδ,hsubB,hline,_,hsys_loc,hf,_⟩ := hloc z hzB
      obtain ⟨t₁,ht₁,t₂,ht₂,hrz⟩ := Snapshot.spanning_pair (hsys.spans z hzB)
      let Uz : Set Point := {w ∈ ball z δ | regular (u t₁) (u t₂) w}
      have hUzo : IsOpen Uz := isOpen_iff_mem_nhds.mpr fun w hw =>
        Filter.inter_mem ((open_ball z δ).mem_nhds hw.1)
          ((anaTangent (hsys.analytic t₁ ht₁ w (hsubB hw.1))
            (hsys.analytic t₂ ht₂ w (hsubB hw.1))).continuousAt.eventually_ne hw.2)
      have hchz : Snapshot.Chart Uz (u t₁) (u t₂) :=
        ⟨hUzo,fun w hw => (hsys.analytic t₁ ht₁ w (hsubB hw.1)).contDiffAt,
          fun w hw => (hsys.analytic t₂ ht₂ w (hsubB hw.1)).contDiffAt,
          fun _ hw => hw.2⟩
      have hzU : z ∈ Uz := ⟨mem_ball hδ,hrz⟩
      obtain ⟨N,hN,hN_same⟩ := hchz.near_diagonal hzU
      have hZ_zero (w : Point) (hw : w ∈ Uz) : Z (u t₁) (u t₂) (A₀.dist 0) w = 0 := by
        have hgr : gradient r w = deriv F (A₀.dist 0 w) • gradient (A₀.dist 0) w := by
          rw [grad_congr (hf.represents.eventuallyEq_of_mem ((open_ball z δ).mem_nhds hw.1)),
            Weighted.grad_scalar (hf.toDistanceLabel.ana hw.1).differentiableAt
              (hf.analytic _ (mem_image_of_mem _ hw.1)).differentiableAt]
        have hderiv_ne : deriv F (A₀.dist 0 w) ≠ 0 := by
          intro h0
          rw [h0,zero_smul] at hgr
          exact hline.reg w hw.1 (by simp [hgr])
        have hbas_r : basicOnArcs (u t₁) (u t₂) Uz r := by
          intro q' hq' x' hx' y' hy'
          have hch_q' := hsys_loc.change ht₁ ht₂ hq'.1 hq'.2
          have ha1 : x' ∈ arc r s (ball z δ) q' := by
            rw [hch_q'.1]
            exact Snapshot.arc_subset (fun _ (hp' : _ ∈ Uz) => hp'.1) hq' hx'
          have ha2 : y' ∈ arc r s (ball z δ) q' := by
            rw [hch_q'.1]
            exact Snapshot.arc_subset (fun _ (hp' : _ ∈ Uz) => hp'.1) hq' hy'
          exact (on_arc ha1).2.1.trans (on_arc ha2).2.1.symm
        have hZr : Z (u t₁) (u t₂) r w = 0 :=
          (to_basic hUzo (fun p' hp' => hsys.analytic t₁ ht₁ p' (hsubB hp'.1))
            (fun p' hp' => hsys.analytic t₂ ht₂ p' (hsubB hp'.1))
            (fun p' hp' => hline.first p' hp'.1) hw hbas_r).zero
        rw [Z_eq_dot_val (hline.first w hw.1),hgr,dotProduct_smul,smul_eq_mul,
          ← Z_eq_dot_val (hdist_ana w (hsubB hw.1))] at hZr
        exact (mul_eq_zero.mp hZr).resolve_left hderiv_ne
      filter_upwards [hUzo.mem_nhds hzU,hN] with w hwU hwN hwA
      have hpair : pair (u t₁) (u t₂) z = pair (u t₁) (u t₂) w :=
        pair_eq_iff.mpr
          ⟨hsys.basic t₁ ht₁ q hq z hz w hwA,hsys.basic t₂ ht₂ q hq z hz w hwA⟩
      have hw_arc : w ∈ arc (u t₁) (u t₂) Uz z := hN_same z (mem_of_mem_nhds hN) w hwN hpair
      have hregA : RegularArc (u t₁) (u t₂) Uz z :=
        ⟨hUzo,hzU,fun p' hp' => hsys.analytic t₁ ht₁ p' (hsubB hp'.1),
          fun p' hp' => hsys.analytic t₂ ht₂ p' (hsubB hp'.1),
          fun p' hp' => (show p' ∈ Uz from (on_arc hp').1).2⟩
      have hc := hregA.constant (f := A₀.dist 0)
        (fun p' hp' => hdist_ana p' (hsubB (show p' ∈ Uz from (on_arc hp').1).1))
        (fun p' hp' => hZ_zero p' (show p' ∈ Uz from (on_arc hp').1))
      exact (hc w hw_arc).trans (hc z (mem_arc _ _ hzU)).symm
    have hconst (z : Point) (hz : z ∈ A) : A₀.dist 0 z = A₀.dist 0 q := by
      by_contra hne
      let O₁ : Set Point := ⋃ w ∈ {p' ∈ A | A₀.dist 0 p' = A₀.dist 0 q},
        interior {p' | p' ∈ A → A₀.dist 0 p' = A₀.dist 0 w}
      let O₂ : Set Point := ⋃ w ∈ {p' ∈ A | A₀.dist 0 p' ≠ A₀.dist 0 q},
        interior {p' | p' ∈ A → A₀.dist 0 p' = A₀.dist 0 w}
      have hO₁ : IsOpen O₁ := isOpen_biUnion fun _ _ => isOpen_interior
      have hO₂ : IsOpen O₂ := isOpen_biUnion fun _ _ => isOpen_interior
      obtain ⟨u',huA,hu1,hu2⟩ := isPreconnected_connectedComponentIn O₁ O₂ hO₁ hO₂
        (fun w hw => by
          by_cases he : A₀.dist 0 w = A₀.dist 0 q
          · left; simp only [O₁,mem_iUnion,exists_prop]
            exact ⟨w,⟨hw,he⟩,mem_interior_iff_mem_nhds.mpr (hstep hw)⟩
          · right; simp only [O₂,mem_iUnion,exists_prop]
            exact ⟨w,⟨hw,he⟩,mem_interior_iff_mem_nhds.mpr (hstep hw)⟩)
        ⟨q,mem_arc _ _ hq,by
          simp only [O₁,mem_iUnion,exists_prop]
          exact ⟨q,⟨mem_arc _ _ hq,rfl⟩,mem_interior_iff_mem_nhds.mpr (hstep (mem_arc _ _ hq))⟩⟩
        ⟨z,hz,by
          simp only [O₂,mem_iUnion,exists_prop]
          exact ⟨z,⟨hz,hne⟩,mem_interior_iff_mem_nhds.mpr (hstep hz)⟩⟩
      simp only [O₁,O₂,mem_iUnion,exists_prop] at hu1 hu2
      obtain ⟨w₁,⟨_,hw₁⟩,h1⟩ := hu1
      obtain ⟨w₂,⟨_,hw₂⟩,h2⟩ := hu2
      exact hw₂ ((interior_subset h2 huA).symm.trans ((interior_subset h1 huA).trans hw₁))
    exact (hconst x hx).trans (hconst y hy).symm
  cases A₀ with
  | plane d =>
    have hd : d ⬝ᵥ d = 1 := hv₀
    left
    refine ⟨d,hd,by rw [← Vertical.plane_eq d]; exact hdist_ana,
      fun y _ => by rw [← Vertical.plane_eq d]; exact Support.grad_plane d 0 y,
      fun y _ => lap_plane_safe hd y,
      by rw [← Vertical.plane_eq d]; exact hdist_bas,
      fun p hp => ?_⟩
    obtain ⟨δ,r,s,A',W',V',F,hδ,hsubB,hline,horth,hsys_loc,hf,_⟩ := hloc p hp
    exact ⟨δ,r,s,A',W',V',F,hδ,hsubB,hline,horth,hsys_loc,hf,
      Vertical.plane hline horth hf hsys_loc (mem_ball hδ)⟩
  | radial o d =>
    rcases (show AxisDir d from hv₀) with rfl | hd
    · right; left
      refine ⟨o,fun ho => hn₀ o ho (by simp [Support.field,proj]),
        by rw [← Vertical.sphere_eq o]; exact hdist_ana,
        fun y hy => by rw [← Vertical.sphere_eq o]; exact hdist_unit y hy,
        fun y hy => by
          rw [← Vertical.sphere_eq o]
          have := Support.radial_lap (o := o) (d := 0) hv₀ (hn₀ y hy) 0
          simpa [dotProduct_zero] using this,
        by rw [← Vertical.sphere_eq o]; exact hdist_bas,
        fun p hp => ?_⟩
      obtain ⟨δ,r,s,A',W',V',F,hδ,hsubB,hline,horth,hsys_loc,hf,_⟩ := hloc p hp
      exact ⟨δ,r,s,A',W',V',F,hδ,hsubB,hline,horth,hsys_loc,hf,
        Vertical.sphere hline horth hf hsys_loc (mem_ball hδ)⟩
    · right; right
      refine ⟨o,d,hd,hn₀,hdist_ana,hdist_unit,
        fun y hy => by
          have := Support.radial_lap (o := o) (d := d) hv₀ (hn₀ y hy) 0
          norm_num [hd] at this
          rw [one_div]; exact this,
        hdist_bas,
        fun p hp => ?_⟩
      obtain ⟨δ,r,s,A',W',V',F,hδ,hsubB,hline,horth,hsys_loc,hf,_⟩ := hloc p hp
      exact ⟨δ,r,s,A',W',V',F,hδ,hsubB,hline,horth,hsys_loc,hf,
        Vertical.cylinder hline horth hf hd hδ hsys_loc⟩

end Moving.Spatial.Parabolic
end Heat.Flows
