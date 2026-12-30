module

public import Heat.Flows.ParabolicGlobal

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Moving.Spatial.Parabolic
open Heat.Helmholtz Transnormal Quadratic

/-- Equality of geometric transnormal supports: parallel plane normals,
identical sphere centres, or identical cylinder axes. -/
def SameSupport : Support → Support → Prop
  | .plane d₁, .plane d₂ => d₁ = d₂ ∨ d₁ = -d₂
  | .radial o₁ d₁, .radial o₂ d₂ => (d₁ = d₂ ∨ d₁ = -d₂) ∧ proj d₁ (o₂ - o₁) = 0
  | _, _ => False

private lemma ball_sub_metric (p : Point) (δ : ℝ) : ball p δ ⊆ Metric.ball p δ := by
  rintro z ⟨hδ,hz⟩
  change 0 < δ at hδ
  change (z 0 - p 0) ^ 2 + (z 1 - p 1) ^ 2 + (z 2 - p 2) ^ 2 < δ ^ 2 at hz
  rw [Metric.mem_ball,dist_eq_norm,pi_norm_lt_iff hδ]
  intro i
  rw [Real.norm_eq_abs,Pi.sub_apply]
  have hsq : (z i - p i) ^ 2 < δ ^ 2 := by
    fin_cases i
    · change (z 0 - p 0) ^ 2 < δ ^ 2; nlinarith [sq_nonneg (z 1 - p 1),sq_nonneg (z 2 - p 2)]
    · change (z 1 - p 1) ^ 2 < δ ^ 2; nlinarith [sq_nonneg (z 0 - p 0),sq_nonneg (z 2 - p 2)]
    · change (z 2 - p 2) ^ 2 < δ ^ 2; nlinarith [sq_nonneg (z 0 - p 0),sq_nonneg (z 1 - p 1)]
  nlinarith [abs_nonneg (z i - p i),sq_abs (z i - p i)]

private lemma proj_neg (d u : Point) : proj (-d) u = proj d u := by
  simp [proj]

private lemma cross_all_zero {w : Point} (h : ∀ u : Point, u ⨯₃ w = 0) : w = 0 := by
  have h0 := h ![1,0,0]
  have h1 := h ![0,1,0]
  funext i; fin_cases i
  · have := congrFun h1 2
    simpa [crossProduct] using this
  · have := congrFun h0 2
    simpa [crossProduct] using this
  · have := congrFun h0 1
    simpa [crossProduct] using this

private lemma dir_eq_or_neg {d₁ d₂ : Point}
    (h1 : d₁ ⬝ᵥ d₁ = 1) (h2 : d₂ ⬝ᵥ d₂ = 1) (hc : d₁ ⨯₃ d₂ = 0) :
    d₁ = d₂ ∨ d₁ = -d₂ := by
  have hn1 : d₁ ≠ 0 := fun hz => by simp [hz] at h1
  obtain ⟨k,hk⟩ := parallel hc hn1
  have hk2 : k ^ 2 = 1 := by
    have hd := congrArg (fun v : Point => v ⬝ᵥ v) hk
    rw [h2,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,h1] at hd
    nlinarith
  rcases sq_eq_one_iff.mp hk2 with rfl | rfl
  · left; simpa using hk.symm
  · right; simpa using (congrArg Neg.neg hk).symm

private lemma deriv_field_cross_zero {a₁ a₂ : Support} {W : Set Point} {y : Point}
    (hWo : IsOpen W) (hy : y ∈ W)
    (hc : ∀ z ∈ W, a₁.field z ⨯₃ a₂.field z = 0) (u : Point) :
    D u a₁.field y ⨯₃ a₂.field y + a₁.field y ⨯₃ D u a₂.field y = 0 := by
  have he : (fun z => a₁.field z ⨯₃ a₂.field z) =ᶠ[𝓝 y] fun _ => 0 :=
    Filter.Eventually.mono (hWo.mem_nhds hy) hc
  have hd := D_congr u he
  rwa [D_cross u (a₁.analytic y) (a₂.analytic y),D_const] at hd

private lemma D_plane (d u x : Point) : D u (Support.plane d).field x = 0 :=
  D_const u x d

/-- Geometric support rigidity: if two valid transnormal supports have
nowhere-vanishing parallel fields on a nonempty open set `W`, then
they represent the exact same plane direction, sphere centre, or cylinder
axis. -/
theorem support_rigidity {a₁ a₂ : Support} {W : Set Point}
    (hv₁ : a₁.Valid) (hv₂ : a₂.Valid) (hWo : IsOpen W) (hne : W.Nonempty)
    (hn₁ : ∀ y ∈ W, a₁.field y ≠ 0) (hn₂ : ∀ y ∈ W, a₂.field y ≠ 0)
    (hc : ∀ y ∈ W, a₁.field y ⨯₃ a₂.field y = 0) :
    SameSupport a₁ a₂ := by
  obtain ⟨y,hy⟩ := hne
  cases a₁ with
  | plane d₁ =>
    have hd₁ : d₁ ⬝ᵥ d₁ = 1 := hv₁
    cases a₂ with
    | plane d₂ =>
      exact dir_eq_or_neg hd₁ hv₂ (hc y hy)
    | radial o₂ d₂ =>
      exfalso
      have hd₁_ne : d₁ ≠ 0 := fun hz => by simp [hz] at hd₁
      apply hd₁_ne
      apply proj_characterizes hv₂
      intro u
      have hd := deriv_field_cross_zero hWo hy hc u
      rw [D_plane,map_zero,LinearMap.zero_apply,zero_add,Support.deriv_radial] at hd
      change d₁ ⨯₃ proj d₂ u = 0 at hd
      rw [← neg_eq_zero,cross_anticomm,hd]
  | radial o₁ d₁ =>
    cases a₂ with
    | plane d₂ =>
      exfalso
      have hd₂ : d₂ ⬝ᵥ d₂ = 1 := hv₂
      have hd₂_ne : d₂ ≠ 0 := fun hz => by simp [hz] at hd₂
      apply hd₂_ne
      apply proj_characterizes hv₁
      intro u
      have hd := deriv_field_cross_zero hWo hy hc u
      rw [D_plane,map_zero,add_zero,Support.deriv_radial] at hd
      exact hd
    | radial o₂ d₂ =>
      rcases hv₁ with rfl | hd₁ <;> rcases hv₂ with rfl | hd₂
      · refine ⟨Or.inl rfl,?_⟩
        have hw : o₁ - o₂ = 0 := cross_all_zero fun u => by
          have hd := deriv_field_cross_zero hWo hy hc u
          rw [Support.deriv_radial,Support.deriv_radial] at hd
          change proj 0 u ⨯₃ proj 0 (y - o₂) + proj 0 (y - o₁) ⨯₃ proj 0 u = 0 at hd
          simp only [proj,dotProduct_zero,zero_smul,sub_zero] at hd
          rw [show (y - o₁) ⨯₃ u = -(u ⨯₃ (y - o₁)) by
            rw [cross_anticomm u (y - o₁)],← sub_eq_add_neg,← map_sub] at hd
          have hsub : (y - o₂) - (y - o₁) = o₁ - o₂ := by abel
          rw [hsub] at hd; exact hd
        have ho : o₂ - o₁ = 0 := by
          have := congrArg Neg.neg hw; simpa [neg_sub] using this
        simp [proj,ho]
      · exfalso
        have hd := deriv_field_cross_zero hWo hy hc d₂
        rw [Support.deriv_radial,Support.deriv_radial] at hd
        have hpd2 : proj d₂ d₂ = 0 := by simp [proj,hd₂]
        rw [hpd2,map_zero,add_zero] at hd
        change proj 0 d₂ ⨯₃ proj d₂ (y - o₂) = 0 at hd
        have h0 : proj 0 d₂ = d₂ := by simp [proj]
        rw [h0] at hd
        have hperp : proj d₂ (y - o₂) ⬝ᵥ d₂ = 0 := proj_perp (Or.inr hd₂) _
        have hz := cross_dot_cross d₂ (proj d₂ (y - o₂)) d₂ (proj d₂ (y - o₂))
        rw [hd,zero_dotProduct,hd₂,dotProduct_comm d₂ (proj d₂ (y - o₂)),hperp,
          one_mul,zero_mul,sub_zero] at hz
        exact (dot_ne (hn₂ y hy)) hz.symm
      · exfalso
        have hd := deriv_field_cross_zero hWo hy hc d₁
        rw [Support.deriv_radial,Support.deriv_radial] at hd
        have hpd1 : proj d₁ d₁ = 0 := by simp [proj,hd₁]
        rw [hpd1,map_zero,LinearMap.zero_apply,zero_add] at hd
        change proj d₁ (y - o₁) ⨯₃ proj 0 d₁ = 0 at hd
        have h0 : proj 0 d₁ = d₁ := by simp [proj]
        rw [h0] at hd
        have hperp : proj d₁ (y - o₁) ⬝ᵥ d₁ = 0 := proj_perp (Or.inr hd₁) _
        have hz := cross_dot_cross (proj d₁ (y - o₁)) d₁ (proj d₁ (y - o₁)) d₁
        rw [hd,zero_dotProduct,hd₁,hperp,dotProduct_comm d₁ (proj d₁ (y - o₁)),hperp,
          mul_one,zero_mul,sub_zero] at hz
        exact (dot_ne (hn₁ y hy)) hz.symm
      · have hpd : ∀ z ∈ W, proj d₁ (z - o₁) ⨯₃ proj d₂ d₁ = 0 := by
          intro z hz
          have hd := deriv_field_cross_zero hWo hz hc d₁
          rw [Support.deriv_radial,Support.deriv_radial] at hd
          have hpd1 : proj d₁ d₁ = 0 := by simp [proj,hd₁]
          rwa [hpd1,map_zero,LinearMap.zero_apply,zero_add] at hd
        have hproj0 : proj d₂ d₁ = 0 := by
          apply proj_characterizes (Or.inr hd₁)
          intro w
          have he : (fun z => proj d₁ (z - o₁) ⨯₃ proj d₂ d₁) =ᶠ[𝓝 y] fun _ => 0 :=
            Filter.Eventually.mono (hWo.mem_nhds hy) hpd
          have hd := D_congr w he
          have ha1 : AnalyticAt ℝ (Support.radial o₁ d₁).field y := (Support.radial o₁ d₁).analytic y
          change D w (fun z => (Support.radial o₁ d₁).field z ⨯₃ proj d₂ d₁) y =
            D w (fun _ => (0 : Point)) y at hd
          rw [D_cross w ha1 analyticAt_const,D_const w y,D_const w y,
            map_zero,add_zero,Support.deriv_radial] at hd
          exact hd
        have hdir : d₁ = d₂ ∨ d₁ = -d₂ := by
          have he : d₁ = (d₁ ⬝ᵥ d₂) • d₂ := sub_eq_zero.mp hproj0
          have hk2 : (d₁ ⬝ᵥ d₂) ^ 2 = 1 := by
            have := congrArg (fun v : Point => v ⬝ᵥ v) he
            rw [hd₁,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,hd₂] at this
            nlinarith
          rcases sq_eq_one_iff.mp hk2 with h1 | h1
          · left; simpa [h1] using he
          · right; simpa [h1] using he
        have hpeq : ∀ u : Point, proj d₂ u = proj d₁ u := by
          intro u
          rcases hdir with h1 | h1
          · rw [h1]
          · rw [h1,proj_neg]
        refine ⟨hdir,?_⟩
        have haxis : proj d₁ (o₁ - o₂) = 0 := by
          apply proj_characterizes (Or.inr hd₁)
          intro u
          have hd := deriv_field_cross_zero hWo hy hc u
          rw [Support.deriv_radial,Support.deriv_radial,hpeq u] at hd
          change proj d₁ u ⨯₃ proj d₂ (y - o₂) + proj d₁ (y - o₁) ⨯₃ proj d₁ u = 0 at hd
          rw [hpeq (y - o₂),show proj d₁ (y - o₁) ⨯₃ proj d₁ u =
            -(proj d₁ u ⨯₃ proj d₁ (y - o₁)) by rw [cross_anticomm (proj d₁ u) (proj d₁ (y - o₁))],
            ← sub_eq_add_neg,← map_sub] at hd
          have hsub : proj d₁ (y - o₂) - proj d₁ (y - o₁) = proj d₁ (o₁ - o₂) := by
            rw [proj_sub,proj_sub,proj_sub]; abel
          rw [hsub] at hd; exact hd
        have he : o₂ - o₁ = -(o₁ - o₂) := by funext i; simp
        rw [he,show -(o₁ - o₂) = (-1 : ℝ) • (o₁ - o₂) by simp,proj_smul,haxis,smul_zero]

/-- Transfer a `Form` between two equivalent transnormal supports. -/
lemma Form.of_sameSupport {B : Set Point} {r : Scalar} {a₁ a₂ : Support} {F : ℝ → ℝ}
    (hf : Form B r a₁ F) (hvalid : a₂.Valid) (hsm : SameSupport a₁ a₂) :
    ∃ G : ℝ → ℝ, Form B r a₂ G := by
  cases a₁ with
  | plane d₁ =>
    cases a₂ with
    | plane d₂ =>
      rcases hsm with h1 | h1
      · rw [← h1]; exact ⟨F,hf⟩
      · have hd2 : d₂ = -d₁ := by rw [h1,neg_neg]
        subst hd2
        let G : ℝ → ℝ := fun t => F (-t)
        have hdist : ∀ x : Point, (Support.plane (-d₁)).dist 0 x = -((Support.plane d₁).dist 0 x) :=
          fun x => by simp [Support.dist]
        have hmap : ∀ t ∈ (Support.plane (-d₁)).dist 0 '' B, -t ∈ (Support.plane d₁).dist 0 '' B := by
          rintro _ ⟨x,hx,rfl⟩
          exact ⟨x,hx,by rw [hdist x,neg_neg]⟩
        refine ⟨G,⟨hvalid,fun x hx he => hf.regular x hx (neg_eq_zero.mp he)⟩,
          fun t ht => (hf.analytic (-t) (hmap t ht)).comp (f := Neg.neg) analyticAt_id.neg,
          fun x hx => by change r x = F (-((Support.plane (-d₁)).dist 0 x))
                         rw [hdist x,neg_neg]; exact hf.represents hx,
          fun t ht => by
            have hdF := (hf.analytic (-t) (hmap t ht)).differentiableAt.hasDerivAt
            have hdG : HasDerivAt G (deriv F (-t) * (-1)) t := hdF.comp t (hasDerivAt_neg t)
            rw [hdG.deriv]
            exact mul_ne_zero (hf.derivative (-t) (hmap t ht)) (by norm_num),
          fun u hu v hv he => neg_injective (hf.injective (hmap u hu) (hmap v hv) he)⟩
    | radial _ _ => exact hsm.elim
  | radial o₁ d₁ =>
    cases a₂ with
    | plane _ => exact hsm.elim
    | radial o₂ d₂ =>
      have hfeq : ∀ x : Point, (Support.radial o₂ d₂).field x = (Support.radial o₁ d₁).field x := by
        intro x
        have hpeq : ∀ u, proj d₂ u = proj d₁ u := fun u => by
          have h12 := hsm.1
          rcases h12 with h1 | h1
          · rw [← h1]
          · have hd2 : d₂ = -d₁ := by rw [h1,neg_neg]
            rw [hd2,proj_neg]
        have h21 : proj d₁ (o₂ - o₁) = 0 := hsm.2
        rw [proj_sub] at h21
        change proj d₂ (x - o₂) = proj d₁ (x - o₁)
        rw [hpeq,proj_sub,proj_sub,sub_eq_zero.mp h21]
      have hdeq : (Support.radial o₂ d₂).dist 0 = (Support.radial o₁ d₁).dist 0 := by
        funext x
        change √((Support.radial o₂ d₂).field x ⬝ᵥ (Support.radial o₂ d₂).field x) =
          √((Support.radial o₁ d₁).field x ⬝ᵥ (Support.radial o₁ d₁).field x)
        rw [hfeq x]
      exact ⟨F,⟨hvalid,fun x hx => by rw [hfeq x]; exact hf.regular x hx⟩,
        hdeq ▸ hf.analytic,hdeq ▸ hf.represents,hdeq ▸ hf.derivative,hdeq ▸ hf.injective⟩

/-- Global transnormal support theorem (`thm:rank1-global` Case A):
if a connected Regime I rank-one system is everywhere transnormal, then
there exists a SINGLE global valid `Support` `A₀` (a fixed plane normal,
sphere centre outside `B`, or cylinder axis disjoint from `B`) such that
every point `p ∈ B` admits a local orthogonal vertical `LineChart` whose
first label is an analytic strictly monotone function of `A₀.dist 0`
(`Form (ball p δ) r A₀ F`). -/
theorem parabolic_global_support {B : Set Point} {I : Set ℝ} {a b : Scalar}
    {u : ℝ → Scalar}
    (hsys : Snapshot.System B I a b u) (hi : IsPreconnected I)
    (hm : ∀ x ∈ B, arcRank a b B x = 2)
    (hreg1 : Snapshot.Regime.I.holds a b B) (hB : B.Nonempty)
    (htrans : ∀ p ∈ B, TransnormalPoint B I u p) :
    ∃ A₀ : Support, A₀.Valid ∧ (∀ y ∈ B, A₀.field y ≠ 0) ∧
      ∀ p ∈ B, ∃ (δ : ℝ) (r s : Scalar) (A' : Labels → Point)
          (W' V' : Labels → Labels) (F : ℝ → ℝ),
        0 < δ ∧ ball p δ ⊆ B ∧
        LineChart (ball p δ) r s A' vertical W' V' ∧
        (∀ y ∈ ball p δ, gradient r y ⬝ᵥ gradient s y = 0) ∧
        Snapshot.System (ball p δ) I r s u ∧
        Form (ball p δ) r A₀ F ∧
        Vertical.Models p δ r s := by
  have hlocal {p : Point} (hp : p ∈ B) :
      ∃ (δ : ℝ) (r s : Scalar) (A' : Labels → Point) (W' V' : Labels → Labels)
        (a₀ : Support) (F : ℝ → ℝ),
        0 < δ ∧ ball p δ ⊆ B ∧
        LineChart (ball p δ) r s A' vertical W' V' ∧
        (∀ y ∈ ball p δ, gradient r y ⬝ᵥ gradient s y = 0) ∧
        Snapshot.System (ball p δ) I r s u ∧
        Form (ball p δ) r a₀ F ∧
        Vertical.Models p δ r s := by
    obtain ⟨δ,r,s,A',W',V',hδ,hsubB,hline,horth,_,hsys_loc,_,_⟩ :=
      parabolic_local_classification hsys hi hm hreg1 hp
    have hdep : Depends r (speed r) p := by
      refine ⟨speed_analytic (hline.first p (mem_ball hδ)),?_⟩
      filter_upwards [(open_ball p δ).mem_nhds (mem_ball hδ)] with y hy v hv
      have hz := (transnormalPoint_iff hline hsubB horth hsys_loc hy).mp (htrans y (hsubB hy))
      have hn : gradient r y ≠ 0 := fun h0 => hline.reg y hy (by simp [h0])
      obtain ⟨k,hk⟩ := parallel (by rw [← neg_eq_zero,cross_anticomm,hz]) hn
      rw [D_grad v (speed_analytic (hline.first y hy)),hk,smul_dotProduct,smul_eq_mul,hv,mul_zero]
    obtain ⟨a₀,F,hf⟩ := Vertical.form hline rfl hsys_loc horth (mem_ball hδ) hdep
    exact ⟨δ,r,s,A',W',V',a₀,F,hδ,hsubB,hline,horth,hsys_loc,hf,
      Vertical.models hline horth hδ hsys_loc (mem_ball hδ) hdep⟩
  have hform_align {U : Set Point} {r : Scalar} {A : Support} {F : ℝ → ℝ}
      (hUo : IsOpen U) (hf : Form U r A F) :
      ∀ y ∈ U, A.field y ⨯₃ gradient r y = 0 := by
    intro y hy
    have hgr : gradient r y = deriv F (A.dist 0 y) • gradient (A.dist 0) y := by
      rw [grad_congr (hf.represents.eventuallyEq_of_mem (hUo.mem_nhds hy)),
        Weighted.grad_scalar (hf.toDistanceLabel.ana hy).differentiableAt
          (hf.analytic _ (mem_image_of_mem _ hy)).differentiableAt]
    have hal : A.aligns (A.dist 0) y := by
      cases A with
      | plane d =>
        have hg : gradient ((Support.plane d).dist 0) y = d := by
          funext i
          have h1 := D_grad (Pi.single i 1) (hf.toDistanceLabel.ana hy)
          have h2 : D (Pi.single i 1) (fun x : Point => d ⬝ᵥ x + 0) y = d i := by
            have hd_dot : AnalyticAt ℝ (fun x : Point => d ⬝ᵥ x) y :=
              anaDot (analyticAt_const (v := d)) analyticAt_id
            have hdd := D_dot (Pi.single i 1) (analyticAt_const (v := d)) (analyticAt_id (z := y))
            change D (Pi.single i 1) (fun x : Point => d ⬝ᵥ x) y =
              D (Pi.single i 1) (fun _ : Point => d) y ⬝ᵥ y +
              d ⬝ᵥ D (Pi.single i 1) (fun x : Point => x) y at hdd
            rw [D_const,D_id,zero_dotProduct,zero_add] at hdd
            rw [D_add _ hd_dot analyticAt_const,hdd,D_const,add_zero]
            simp [dotProduct,Pi.single_apply]
          change D (Pi.single i 1) (fun x : Point => d ⬝ᵥ x + 0) y = _ at h1
          have := h1.symm.trans h2
          simpa [dotProduct,Pi.single_apply] using this
        simp [Support.aligns,Support.field,hg,cross_self]
      | radial o d =>
        have hn := hf.regular y hy
        have hsq : gradient ((Support.radial o d).dist 0) y =
            ((Support.radial o d).dist 0 y)⁻¹ • proj d (y - o) := by
          have hpos : 0 < (Support.radial o d).dist 0 y := Support.radial_pos hn 0
          apply funext; intro i
          have hgrad_dot : D (Pi.single i 1) (fun x => proj d (x - o) ⬝ᵥ proj d (x - o)) y =
              2 * (proj d (y - o) i) := by
            have h1 : AnalyticAt ℝ (fun x => proj d (x - o)) y :=
              (Support.radial o d).analytic y
            have hD := D_dot (Pi.single i 1) h1 h1
            change D (Pi.single i 1) (fun x => proj d (x - o) ⬝ᵥ proj d (x - o)) y =
              D (Pi.single i 1) (Support.radial o d).field y ⬝ᵥ proj d (y - o) +
              proj d (y - o) ⬝ᵥ D (Pi.single i 1) (Support.radial o d).field y at hD
            rw [hD,Support.deriv_radial,dotProduct_comm _ (proj d (y - o)),
              ← two_mul,← proj_dot d (proj d (y - o)) (Pi.single i 1),proj_self hf.valid,
              show proj d (y - o) ⬝ᵥ Pi.single i 1 = proj d (y - o) i by
                simp [dotProduct,Pi.single_apply]]
          have hD := D_sqrt (Pi.single i 1)
            (anaDot ((Support.radial o d).analytic y) ((Support.radial o d).analytic y))
            (dot_ne hn)
          have hLHS : D (Pi.single i 1) ((Support.radial o d).dist 0) y =
              gradient ((Support.radial o d).dist 0) y i := by
            have := D_grad (Pi.single i 1) (hf.toDistanceLabel.ana hy)
            simpa [dotProduct,Pi.single_apply] using this
          change D (Pi.single i 1) ((Support.radial o d).dist 0) y =
            D (Pi.single i 1) (fun x => proj d (x - o) ⬝ᵥ proj d (x - o)) y /
              (2 * (Support.radial o d).dist 0 y) at hD
          rw [hLHS,hgrad_dot] at hD
          rw [hD,Pi.smul_apply,smul_eq_mul]
          field_simp [hpos.ne']
        unfold Support.aligns
        rw [hsq,map_smul]
        change ((Support.radial o d).dist 0 y)⁻¹ • (proj d (y - o) ⨯₃ proj d (y - o)) = 0
        rw [cross_self,smul_zero]
    rw [hgr,map_smul,hal,smul_zero]
  obtain ⟨p₀,hp₀⟩ := hB
  obtain ⟨δ₀,r₀,s₀,A₀',W₀',V₀',A₀,F₀,hδ₀,hsub₀,hline₀,horth₀,hsys₀,hf₀,_⟩ := hlocal hp₀
  let S : Set Point := {p ∈ B | ∃ (δ : ℝ) (r s : Scalar) (A' : Labels → Point)
      (W' V' : Labels → Labels) (F : ℝ → ℝ),
    0 < δ ∧ ball p δ ⊆ B ∧
    LineChart (ball p δ) r s A' vertical W' V' ∧
    (∀ y ∈ ball p δ, gradient r y ⬝ᵥ gradient s y = 0) ∧
    Snapshot.System (ball p δ) I r s u ∧
    Form (ball p δ) r A₀ F ∧
    Vertical.Models p δ r s}
  have hSo : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    rintro p ⟨hpB,δ,r,s,A',W',V',F,hδ,hsubB,hline,horth,hsys_loc,hf,hmod⟩
    filter_upwards [(open_ball p δ).mem_nhds (mem_ball hδ)] with z hz
    obtain ⟨ε,hε,hsubε⟩ := Metric.isOpen_iff.mp (open_ball p δ) z hz
    have hsub' : ball z ε ⊆ ball p δ := (ball_sub_metric z ε).trans hsubε
    have hline' : LineChart (ball z ε) r s A' vertical W' V' :=
      ⟨open_ball z ε,fun w hw => hline.first w (hsub' hw),
        fun w hw => hline.second w (hsub' hw),
        fun w hw => hline.reg w (hsub' hw),
        fun w hw => hline.image w (hsub' hw),
        fun W hW hWo w hw => hline.varies W (hW.trans hsub') hWo w hw⟩
    have horth' : ∀ w ∈ ball z ε, gradient r w ⬝ᵥ gradient s w = 0 :=
      fun w hw => horth w (hsub' hw)
    have hsys' : Snapshot.System (ball z ε) I r s u :=
      ⟨⟨open_ball z ε,fun w hw => hsys_loc.left w (hsub' hw),
        fun w hw => hsys_loc.right w (hsub' hw),
        fun w hw => hsys_loc.reg w (hsub' hw)⟩,
        preconnected_ball z ε,hsys_loc.time,
        ⟨fun t ht w hw => hsys_loc.heat.heat t ht w (hsub' hw),
         fun t ht w hw => hsys_loc.heat.field t ht w (hsub' hw),
         fun t ht w hw => hsys_loc.heat.grad t ht w (hsub' hw),
         fun t ht w hw => hsys_loc.heat.lap t ht w (hsub' hw)⟩,
        fun t ht x hx y hy w hw =>
          hsys_loc.basic t ht x (hsub' hx) y (Snapshot.arc_subset hsub' hx hy)
            w (Snapshot.arc_subset hsub' hx hw),
        fun w hw => hsys_loc.spans w (hsub' hw)⟩
    have hdep' : Depends r (speed r) z := by
      refine ⟨speed_analytic (hline'.first z (mem_ball hε)),?_⟩
      filter_upwards [(open_ball z ε).mem_nhds (mem_ball hε)] with w hw v hv
      have hz0 := (transnormalPoint_iff hline' (hsub'.trans hsubB) horth' hsys' hw).mp
        (htrans w (hsubB (hsub' hw)))
      have hn : gradient r w ≠ 0 := fun h0 => hline'.reg w hw (by simp [h0])
      obtain ⟨k,hk⟩ := parallel (by rw [← neg_eq_zero,cross_anticomm,hz0]) hn
      rw [D_grad v (speed_analytic (hline'.first w hw)),hk,smul_dotProduct,smul_eq_mul,hv,mul_zero]
    have him_sub : A₀.dist 0 '' ball z ε ⊆ A₀.dist 0 '' ball p δ := image_mono hsub'
    have hf' : Form (ball z ε) r A₀ F :=
      ⟨⟨hf.valid,fun w hw => hf.regular w (hsub' hw)⟩,
        fun t ht => hf.analytic t (him_sub ht),
        fun w hw => hf.represents (hsub' hw),
        fun t ht => hf.derivative t (him_sub ht),
        hf.injective.mono him_sub⟩
    exact ⟨hsubB (hsub' (mem_ball hε)),ε,r,s,A',W',V',F,hε,hsub'.trans hsubB,
      hline',horth',hsys',hf',Vertical.models hline' horth' hε hsys' (mem_ball hε) hdep'⟩
  have hBdiff_o : IsOpen (B \ S) := by
    apply isOpen_iff_mem_nhds.mpr
    rintro p ⟨hpB,hpnot⟩
    obtain ⟨δ,r,s,A',W',V',a₁,F₁,hδ,hsubB,hline,horth,hsys_loc,hf₁,hmod₁⟩ := hlocal hpB
    filter_upwards [(open_ball p δ).mem_nhds (mem_ball hδ)] with z hz
    refine ⟨hsubB hz,fun hzS => hpnot ?_⟩
    obtain ⟨_,δ₂,r₂,s₂,A₂,W₂,V₂,F₂,hδ₂,_,hline₂,horth₂,hsys₂,hf₂,_⟩ := hzS
    let W := ball p δ ∩ ball z δ₂
    have hWo : IsOpen W := (open_ball p δ).inter (open_ball z δ₂)
    have hWne : W.Nonempty := ⟨z,hz,mem_ball hδ₂⟩
    have hpar_f : ∀ w ∈ W, a₁.field w ⨯₃ A₀.field w = 0 := by
      intro w hw
      have h1 := hform_align (open_ball p δ) hf₁ w hw.1
      have h2 := hform_align (open_ball z δ₂) hf₂ w hw.2
      obtain ⟨hn1,hn2,hpr⟩ := null_direction_unique_system hline hline₂ horth horth₂
        hsys_loc hsys₂ hw.1 hw.2
      obtain ⟨k₁,hk₁⟩ := parallel h1 (hf₁.regular w hw.1)
      obtain ⟨k₂,hk₂⟩ := parallel h2 (hf₂.regular w hw.2)
      obtain ⟨c,hc⟩ := parallel hpr hn1
      have hk1_ne : k₁ ≠ 0 := fun h0 => hn1 (by rw [hk₁,h0,zero_smul])
      have hk2_ne : k₂ ≠ 0 := fun h0 => hn2 (by rw [hk₂,h0,zero_smul])
      have hc_ne : c ≠ 0 := fun h0 => hn2 (by rw [hc,h0,zero_smul])
      have hsm : k₂ • A₀.field w = (c * k₁) • a₁.field w := by
        rw [← hk₂,hc,hk₁,smul_smul]
      have hA0 : A₀.field w = (k₂⁻¹ * (c * k₁)) • a₁.field w := by
        have := congrArg (k₂⁻¹ • ·) hsm
        simpa [inv_smul_smul₀ hk2_ne,smul_smul] using this
      rw [hA0,map_smul,cross_self,smul_zero]
    have hsm : SameSupport a₁ A₀ :=
      support_rigidity hf₁.valid hf₂.valid hWo hWne
        (fun w hw => hf₁.regular w hw.1) (fun w hw => hf₂.regular w hw.2) hpar_f
    obtain ⟨G,hG⟩ := Form.of_sameSupport hf₁ hf₂.valid hsm
    exact ⟨hpB,δ,r,s,A',W',V',G,hδ,hsubB,hline,horth,hsys_loc,hG,hmod₁⟩
  have hsubS : B ⊆ S :=
    hsys.conn.subset_left_of_subset_union hSo hBdiff_o disjoint_sdiff_self_right
      (fun x hx => by by_cases h : x ∈ S <;> [exact Or.inl h; exact Or.inr ⟨hx,h⟩])
      ⟨p₀,hp₀,hp₀,δ₀,r₀,s₀,A₀',W₀',V₀',F₀,hδ₀,hsub₀,hline₀,horth₀,hsys₀,hf₀,
        Vertical.models hline₀ horth₀ hδ₀ hsys₀ (mem_ball hδ₀)
          (by
            refine ⟨speed_analytic (hline₀.first p₀ (mem_ball hδ₀)),?_⟩
            filter_upwards [(open_ball p₀ δ₀).mem_nhds (mem_ball hδ₀)] with y hy v hv
            have hz := (transnormalPoint_iff hline₀ hsub₀ horth₀ hsys₀ hy).mp (htrans y (hsub₀ hy))
            have hn : gradient r₀ y ≠ 0 := fun h0 => hline₀.reg y hy (by simp [h0])
            obtain ⟨k,hk⟩ := parallel (by rw [← neg_eq_zero,cross_anticomm,hz]) hn
            rw [D_grad v (speed_analytic (hline₀.first y hy)),hk,smul_dotProduct,smul_eq_mul,hv,mul_zero])⟩
  refine ⟨A₀,hf₀.valid,fun y hy => ?_,fun p hp => (hsubS hp).2⟩
  obtain ⟨_,δ,_,_,_,_,_,_,hδ,_,_,_,_,hf,_⟩ := hsubS hy
  exact hf.regular y (mem_ball hδ)

end Moving.Spatial.Parabolic
end Heat.Flows
