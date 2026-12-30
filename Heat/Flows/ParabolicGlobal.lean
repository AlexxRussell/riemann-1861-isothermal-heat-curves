module

public import Heat.Flows.ParabolicNull

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Moving.Spatial.Parabolic
open Heat.Helmholtz Transnormal Quadratic

private lemma ball_subset_metric (p : Point) (δ : ℝ) : ball p δ ⊆ Metric.ball p δ := by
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

private lemma metric_subset_ball (p : Point) {δ : ℝ} (hδ : 0 < δ) : Metric.ball p (δ / 2) ⊆ ball p δ := by
  intro z hz
  rw [Metric.mem_ball,dist_eq_norm,pi_norm_lt_iff (by linarith)] at hz
  have h0 : |z 0 - p 0| < δ / 2 := by simpa [Real.norm_eq_abs] using hz 0
  have h1 : |z 1 - p 1| < δ / 2 := by simpa [Real.norm_eq_abs] using hz 1
  have h2 : |z 2 - p 2| < δ / 2 := by simpa [Real.norm_eq_abs] using hz 2
  refine ⟨hδ,?_⟩
  change (z 0 - p 0) ^ 2 + (z 1 - p 1) ^ 2 + (z 2 - p 2) ^ 2 < δ ^ 2
  nlinarith [abs_nonneg (z 0 - p 0),abs_nonneg (z 1 - p 1),abs_nonneg (z 2 - p 2),
    sq_abs (z 0 - p 0),sq_abs (z 1 - p 1),sq_abs (z 2 - p 2)]

private lemma ball_mono (p : Point) {δ₁ δ₂ : ℝ} (h1 : 0 < δ₁) (hle : δ₁ ≤ δ₂) :
    ball p δ₁ ⊆ ball p δ₂ := fun z ⟨_,hz⟩ => by
  change (z 0 - p 0) ^ 2 + (z 1 - p 1) ^ 2 + (z 2 - p 2) ^ 2 < δ₁ ^ 2 at hz
  exact ⟨lt_of_lt_of_le h1 hle,lt_of_lt_of_le hz (by nlinarith)⟩

/-- On any overlap `U = B₁ ∩ B₂` of two regular `C²` charts carrying the
same spanning `Snapshot.System` family `u` on `I`, the connected fibre
arcs through every `y ∈ U` agree identically. -/
private lemma arc_eq_of_systems {B₁ B₂ : Set Point} {I : Set ℝ}
    {r₁ s₁ r₂ s₂ : Scalar} {u : ℝ → Scalar}
    (hsys₁ : Snapshot.System B₁ I r₁ s₁ u)
    (hsys₂ : Snapshot.System B₂ I r₂ s₂ u)
    {y : Point} (hy₁ : y ∈ B₁) (hy₂ : y ∈ B₂) :
    arc r₁ s₁ (B₁ ∩ B₂) y = arc r₂ s₂ (B₁ ∩ B₂) y := by
  let U := B₁ ∩ B₂
  have hUo : IsOpen U := hsys₁.dom.inter hsys₂.dom
  obtain ⟨t₁,ht₁,t₂,ht₂,hr⟩ := Snapshot.spanning_pair (hsys₁.spans y hy₁)
  have hch₁ : Snapshot.Chart U r₁ s₁ :=
    ⟨hUo,fun z hz => (hsys₁.left z hz.1),fun z hz => (hsys₁.right z hz.1),
      fun z hz => hsys₁.reg z hz.1⟩
  have hch₂ : Snapshot.Chart U r₂ s₂ :=
    ⟨hUo,fun z hz => (hsys₂.left z hz.2),fun z hz => (hsys₂.right z hz.2),
      fun z hz => hsys₂.reg z hz.2⟩
  have h1 := hch₁.change (fun z hz => hsys₁.smooth ht₁ z hz.1)
    (fun z hz => hsys₁.smooth ht₂ z hz.1)
    (fun z hz p hp q hq => hsys₁.basic t₁ ht₁ z hz.1 p
      (Snapshot.arc_subset inter_subset_left hz hp) q (Snapshot.arc_subset inter_subset_left hz hq))
    (fun z hz p hp q hq => hsys₁.basic t₂ ht₂ z hz.1 p
      (Snapshot.arc_subset inter_subset_left hz hp) q (Snapshot.arc_subset inter_subset_left hz hq))
    ⟨hy₁,hy₂⟩ hr
  have h2 := hch₂.change (fun z hz => hsys₂.smooth ht₁ z hz.2)
    (fun z hz => hsys₂.smooth ht₂ z hz.2)
    (fun z hz p hp q hq => hsys₂.basic t₁ ht₁ z hz.2 p
      (Snapshot.arc_subset inter_subset_right hz hp) q (Snapshot.arc_subset inter_subset_right hz hq))
    (fun z hz p hp q hq => hsys₂.basic t₂ ht₂ z hz.2 p
      (Snapshot.arc_subset inter_subset_right hz hp) q (Snapshot.arc_subset inter_subset_right hz hq))
    ⟨hy₁,hy₂⟩ hr
  exact h1.1.trans h2.1.symm

/-- Intrinsic uniqueness of the rank-one null direction across any two
overlapping orthogonal vertical `LineChart`s sharing the same spanning
heat family `u` on `I` (requiring no global `TranslationODE.Same`
hypothesis on `B₁ ∩ B₂`). -/
theorem null_direction_unique_system {B₁ B₂ : Set Point} {I : Set ℝ}
    {r₁ s₁ r₂ s₂ : Scalar} {u : ℝ → Scalar}
    {A₁ A₂ : Labels → Point} {W₁ V₁ W₂ V₂ : Labels → Labels}
    (h₁ : LineChart B₁ r₁ s₁ A₁ vertical W₁ V₁)
    (h₂ : LineChart B₂ r₂ s₂ A₂ vertical W₂ V₂)
    (_ho₁ : ∀ y ∈ B₁, gradient r₁ y ⬝ᵥ gradient s₁ y = 0)
    (ho₂ : ∀ y ∈ B₂, gradient r₂ y ⬝ᵥ gradient s₂ y = 0)
    (hsys₁ : Snapshot.System B₁ I r₁ s₁ u)
    (hsys₂ : Snapshot.System B₂ I r₂ s₂ u)
    {y : Point} (hy₁ : y ∈ B₁) (hy₂ : y ∈ B₂) :
    gradient r₁ y ≠ 0 ∧ gradient r₂ y ≠ 0 ∧
      gradient r₁ y ⨯₃ gradient r₂ y = 0 := by
  have hr1_ne : gradient r₁ y ≠ 0 := fun hz => h₁.reg y hy₁ (by simp [hz])
  have hr2_ne : gradient r₂ y ≠ 0 := fun hz => h₂.reg y hy₂ (by simp [hz])
  refine ⟨hr1_ne,hr2_ne,?_⟩
  let U := B₁ ∩ B₂
  have hUo : IsOpen U := h₁.dom.inter h₂.dom
  have hyU : y ∈ U := ⟨hy₁,hy₂⟩
  have hch₂ : Snapshot.Chart U r₂ s₂ :=
    ⟨hUo,fun z hz => (h₂.first z hz.2).contDiffAt,
      fun z hz => (h₂.second z hz.2).contDiffAt,fun z hz => h₂.reg z hz.2⟩
  have harc_eq : ∀ z ∈ U, arc r₁ s₁ U z = arc r₂ s₂ U z :=
    fun z hz => arc_eq_of_systems hsys₁ hsys₂ hz.1 hz.2
  have hb_r1 : basicOnArcs r₂ s₂ U r₁ := by
    intro p hp z hz w hw
    change z ∈ arc r₂ s₂ U p at hz
    change w ∈ arc r₂ s₂ U p at hw
    rw [← harc_eq p hp] at hz hw
    exact (on_arc hz).2.1.trans (on_arc hw).2.1.symm
  obtain ⟨c₁,c₂,hc⟩ := hch₂.gradient_arc
    (fun z hz => (h₁.first z hz.1).contDiffAt) hb_r1 hyU
  have hnorm_const : ∀ z ∈ arc r₂ s₂ U y,
      gradient r₁ z ⬝ᵥ gradient r₁ z = gradient r₁ y ⬝ᵥ gradient r₁ y := by
    intro z hz
    have hz1 : z ∈ B₁ := (on_arc hz).1.1
    have hpair1 : pair r₁ s₁ z = pair r₁ s₁ y := by
      rw [← harc_eq y hyU] at hz
      exact pair_eq_iff.mpr (on_arc hz).2
    obtain ⟨_,hg₁,_⟩ := h₁.image z hz1
    obtain ⟨_,hg₂,_⟩ := h₁.image y hy₁
    have e1 := congrFun hg₁ 0
    have e2 := congrFun hg₂ 0
    simp only [gram,vertical,Split.last,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
      Matrix.cons_val_zero,mul_zero,add_zero,hpair1] at e1 e2
    exact e1.trans e2.symm
  have hrr_eq : ∀ z ∈ arc r₂ s₂ U y,
      c₁ ^ 2 * (A₂ (pair r₂ s₂ y) 0) +
        c₂ ^ 2 * (gradient s₂ z ⬝ᵥ gradient s₂ z) =
      c₁ ^ 2 * (A₂ (pair r₂ s₂ y) 0) +
        c₂ ^ 2 * (gradient s₂ y ⬝ᵥ gradient s₂ y) := by
    intro z hz
    have hz2 : z ∈ B₂ := (on_arc hz).1.2
    have hpair2 : pair r₂ s₂ z = pair r₂ s₂ y := pair_eq_iff.mpr (on_arc hz).2
    obtain ⟨_,hgz,_⟩ := h₂.image z hz2
    obtain ⟨_,hgy,_⟩ := h₂.image y hy₂
    have hA_z : gradient r₂ z ⬝ᵥ gradient r₂ z = A₂ (pair r₂ s₂ y) 0 := by
      simpa [gram,vertical,Split.last,hpair2] using congrFun hgz 0
    have hA_y : gradient r₂ y ⬝ᵥ gradient r₂ y = A₂ (pair r₂ s₂ y) 0 := by
      simpa [gram,vertical,Split.last] using congrFun hgy 0
    have hc_eq := hnorm_const z hz
    rw [hc z hz,hc y (mem_arc r₂ s₂ hyU),
      add_dotProduct,dotProduct_add,dotProduct_add,
      add_dotProduct,dotProduct_add,dotProduct_add,
      smul_dotProduct,dotProduct_smul,smul_dotProduct,dotProduct_smul,
      smul_dotProduct,dotProduct_smul,smul_dotProduct,dotProduct_smul,
      smul_dotProduct,dotProduct_smul,smul_dotProduct,dotProduct_smul,
      smul_dotProduct,dotProduct_smul,smul_dotProduct,dotProduct_smul,
      ho₂ z hz2,ho₂ y hy₂,
      dotProduct_comm (gradient s₂ z) (gradient r₂ z),ho₂ z hz2,
      dotProduct_comm (gradient s₂ y) (gradient r₂ y),ho₂ y hy₂,
      hA_z,hA_y] at hc_eq
    simp only [smul_eq_mul] at hc_eq
    linarith
  have hvar := h₂.varies U inter_subset_right hUo y hyU
  obtain ⟨z,hz,hne⟩ := ((Snapshot.rank_two_test (mem_arc r₂ s₂ hyU)).mp hvar).1
  have hss_ne : gradient s₂ z ⬝ᵥ gradient s₂ z ≠ gradient s₂ y ⬝ᵥ gradient s₂ y := by
    intro heq
    have hz2 : z ∈ B₂ := (on_arc hz).1.2
    have hpair2 : pair r₂ s₂ z = pair r₂ s₂ y := pair_eq_iff.mpr (on_arc hz).2
    obtain ⟨_,hgz,_⟩ := h₂.image z hz2
    obtain ⟨_,hgy,_⟩ := h₂.image y hy₂
    apply hne
    funext i; fin_cases i
    · have e1 := congrFun hgz 0; have e2 := congrFun hgy 0
      simp only [gram,vertical,Split.last,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
        Matrix.cons_val_zero,mul_zero,add_zero,hpair2] at e1 e2
      exact e1.trans e2.symm
    · exact (ho₂ z hz2).trans (ho₂ y hy₂).symm
    · exact heq
  have hc2_zero : c₂ = 0 := by
    have hmul : c₂ ^ 2 * (gradient s₂ z ⬝ᵥ gradient s₂ z -
        gradient s₂ y ⬝ᵥ gradient s₂ y) = 0 := by linarith [hrr_eq z hz]
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hss_ne))
  have hgr := hc y (mem_arc r₂ s₂ hyU)
  rw [hc2_zero,zero_smul,add_zero] at hgr
  rw [hgr,map_smul,LinearMap.smul_apply,cross_self,smul_zero]

/-- Characterization of `Depends r (speed r)` via vanishing cross product
`∇(speed r) ⨯₃ ∇r = 0` in a neighbourhood. -/
private lemma depends_speed_iff_cross {U : Set Point} {r : Scalar} {x : Point}
    (hUo : IsOpen U) (hx : x ∈ U) (hr : AnalyticOnNhd ℝ r U)
    (hn : ∀ y ∈ U, gradient r y ≠ 0) :
    Depends r (speed r) x ↔
      ∀ᶠ y in 𝓝 x, gradient (speed r) y ⨯₃ gradient r y = 0 := by
  constructor
  · intro hd
    filter_upwards [hd.grad_near (hr x hx) (hn x hx)] with y hy
    rw [hy,map_smul,LinearMap.smul_apply,cross_self,smul_zero]
  · intro hc
    refine ⟨speed_analytic (hr x hx),?_⟩
    filter_upwards [hc,hUo.mem_nhds hx] with y hy hyU u hu
    obtain ⟨k,hk⟩ := parallel (by rw [← neg_eq_zero,cross_anticomm,hy]) (hn y hyU)
    rw [D_grad u (speed_analytic (hr y hyU)),hk,smul_dotProduct,smul_eq_mul,hu,mul_zero]

/-- Pointwise invariance of `∇(speed r) ⨯₃ ∇r = 0` under parallel
rescaling of real-analytic gradients `∇r₁ ⨯₃ ∇r₂ = 0`. -/
private lemma speed_cross_iff_of_parallel {U : Set Point} {r₁ r₂ : Scalar} {x : Point}
    (hUo : IsOpen U) (hx : x ∈ U)
    (hr₁ : AnalyticOnNhd ℝ r₁ U) (hr₂ : AnalyticOnNhd ℝ r₂ U)
    (hn₁ : ∀ y ∈ U, gradient r₁ y ≠ 0) (hn₂ : ∀ y ∈ U, gradient r₂ y ≠ 0)
    (hpar : ∀ y ∈ U, gradient r₁ y ⨯₃ gradient r₂ y = 0) :
    gradient (speed r₁) x ⨯₃ gradient r₁ x = 0 ↔
      gradient (speed r₂) x ⨯₃ gradient r₂ x = 0 := by
  have haux {f g : Scalar}
      (hf : AnalyticOnNhd ℝ f U) (hg : AnalyticOnNhd ℝ g U)
      (hnf : ∀ y ∈ U, gradient f y ≠ 0) (hng : ∀ y ∈ U, gradient g y ≠ 0)
      (hfg : ∀ y ∈ U, gradient f y ⨯₃ gradient g y = 0)
      (hz : gradient (speed g) x ⨯₃ gradient g x = 0) :
      gradient (speed f) x ⨯₃ gradient f x = 0 := by
    let c : Scalar := labelSlope g f
    have hc_ana : AnalyticAt ℝ c x := anaLabelSlope (hg x hx) (hf x hx) (hng x hx)
    have hgrad_eq : ∀ y ∈ U, gradient f y = c y • gradient g y := by
      intro y hy
      obtain ⟨k,hk⟩ := parallel (by rw [← neg_eq_zero,cross_anticomm,hfg y hy]) (hng y hy)
      have hkeq : k = c y := by
        have hd := congrArg (· ⬝ᵥ gradient g y) hk
        rw [smul_dotProduct,smul_eq_mul] at hd
        exact (eq_div_iff (dot_ne (hng y hy))).mpr hd.symm
      rw [hkeq] at hk; exact hk
    have hcx_ne : c x ≠ 0 := by
      intro h0
      have := hgrad_eq x hx
      rw [h0,zero_smul] at this
      exact hnf x hx this
    have hdep : Depends g f x := by
      refine ⟨hf x hx,?_⟩
      filter_upwards [hUo.mem_nhds hx] with y hy u hu
      rw [D_grad u (hf y hy),hgrad_eq y hy,smul_dotProduct,smul_eq_mul,hu,mul_zero]
    have hsp_eq : speed f =ᶠ[𝓝 x] fun y => (c y * c y) * speed g y := by
      filter_upwards [hUo.mem_nhds hx] with y hy
      change gradient f y ⬝ᵥ gradient f y = (c y * c y) * (gradient g y ⬝ᵥ gradient g y)
      rw [hgrad_eq y hy,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,mul_assoc]
    obtain ⟨k,hk⟩ := parallel (by rw [← neg_eq_zero,cross_anticomm,hz]) (hng x hx)
    have hperp (u : Point) (hu : gradient f x ⬝ᵥ u = 0) : D u (speed f) x = 0 := by
      have hug : gradient g x ⬝ᵥ u = 0 := by
        rw [hgrad_eq x hx,smul_dotProduct,smul_eq_mul] at hu
        exact (mul_eq_zero.mp hu).resolve_left hcx_ne
      have hDc : D u c x = 0 := hdep.slope_perp (hg x hx) (hng x hx) hug
      have hDg : D u (speed g) x = 0 := by
        rw [D_grad u (speed_analytic (hg x hx)),hk,smul_dotProduct,smul_eq_mul,hug,mul_zero]
      rw [D_congr u hsp_eq,
        D_mul u (anaMul hc_ana hc_ana) (speed_analytic (hg x hx)),
        D_mul u hc_ana hc_ana,hDc,hDg]
      ring
    have hpar_sp := perpendicular_span (hnf x hx)
      (fun u hu => (D_grad u (speed_analytic (hf x hx))).symm.trans (hperp u hu))
    rw [hpar_sp,map_smul,LinearMap.smul_apply,cross_self,smul_zero]
  exact ⟨haux hr₂ hr₁ hn₂ hn₁ (fun y hy => by rw [← neg_eq_zero,cross_anticomm,hpar y hy]),
    haux hr₁ hr₂ hn₁ hn₂ hpar⟩

/-- Intrinsic transnormal predicate at `y ∈ B`: satisfied iff in some
(equivalently every) local orthogonal vertical `LineChart` carrying `u`,
the speed curvature vector `∇(speed r) ⨯₃ ∇r` vanishes at `y`. -/
def TransnormalPoint (B : Set Point) (I : Set ℝ) (u : ℝ → Scalar) (y : Point) : Prop :=
  ∃ (δ : ℝ) (r s : Scalar) (A' : Labels → Point) (W' V' : Labels → Labels),
    0 < δ ∧ ball y δ ⊆ B ∧
    LineChart (ball y δ) r s A' vertical W' V' ∧
    (∀ z ∈ ball y δ, gradient r z ⬝ᵥ gradient s z = 0) ∧
    Snapshot.System (ball y δ) I r s u ∧
    gradient (speed r) y ⨯₃ gradient r y = 0

/-- Chart-independence of `TransnormalPoint`: for ANY local orthogonal
vertical `LineChart` on `U ⊆ B` carrying `u` and any `y ∈ U`,
`TransnormalPoint B I u y ↔ gradient (speed r) y ⨯₃ gradient r y = 0`. -/
theorem transnormalPoint_iff {B U : Set Point} {I : Set ℝ} {r s : Scalar}
    {u : ℝ → Scalar} {A' : Labels → Point} {W' V' : Labels → Labels}
    (h : LineChart U r s A' vertical W' V') (hUB : U ⊆ B)
    (ho : ∀ z ∈ U, gradient r z ⬝ᵥ gradient s z = 0)
    (hsys : Snapshot.System U I r s u)
    {y : Point} (hy : y ∈ U) :
    TransnormalPoint B I u y ↔ gradient (speed r) y ⨯₃ gradient r y = 0 := by
  constructor
  · rintro ⟨δ,r₁,s₁,A₁,W₁,V₁,hδ,_,h₁,ho₁,hsys₁,hz₁⟩
    let W := ball y δ ∩ U
    have hWo : IsOpen W := (open_ball y δ).inter h.dom
    have hyW : y ∈ W := ⟨mem_ball hδ,hy⟩
    have hpar : ∀ z ∈ W, gradient r₁ z ⨯₃ gradient r z = 0 :=
      fun z hz => (null_direction_unique_system h₁ h ho₁ ho hsys₁ hsys hz.1 hz.2).2.2
    have hn₁ : ∀ z ∈ W, gradient r₁ z ≠ 0 :=
      fun z hz => (null_direction_unique_system h₁ h ho₁ ho hsys₁ hsys hz.1 hz.2).1
    have hn₂ : ∀ z ∈ W, gradient r z ≠ 0 :=
      fun z hz => (null_direction_unique_system h₁ h ho₁ ho hsys₁ hsys hz.1 hz.2).2.1
    exact (speed_cross_iff_of_parallel hWo hyW
      (fun z hz => h₁.first z hz.1) (fun z hz => h.first z hz.2) hn₁ hn₂ hpar).mp hz₁
  · intro hz
    obtain ⟨δ,hδ,hsub⟩ := Metric.isOpen_iff.mp h.dom y hy
    have hsub' : ball y δ ⊆ U := (ball_subset_metric y δ).trans hsub
    exact ⟨δ,r,s,A',W',V',hδ,hsub'.trans hUB,
      ⟨open_ball y δ,fun z hz => h.first z (hsub' hz),fun z hz => h.second z (hsub' hz),
        fun z hz => h.reg z (hsub' hz),fun z hz => h.image z (hsub' hz),
        fun W hW hWo z hz => h.varies W (hW.trans hsub') hWo z hz⟩,
      fun z hz => ho z (hsub' hz),
      ⟨⟨open_ball y δ,fun z hz => (hsys.left z (hsub' hz)),fun z hz => (hsys.right z (hsub' hz)),
        fun z hz => hsys.reg z (hsub' hz)⟩,
        preconnected_ball y δ,hsys.time,
        ⟨fun t ht z hz => hsys.heat.heat t ht z (hsub' hz),
         fun t ht z hz => hsys.heat.field t ht z (hsub' hz),
         fun t ht z hz => hsys.heat.grad t ht z (hsub' hz),
         fun t ht z hz => hsys.heat.lap t ht z (hsub' hz)⟩,
        fun t ht p hp q hq w hw =>
          hsys.basic t ht p (hsub' hp) q (Snapshot.arc_subset hsub' hp hq)
            w (Snapshot.arc_subset hsub' hp hw),
        fun z hz => hsys.spans z (hsub' hz)⟩,hz⟩

/-- Global parabolic rank-one dichotomy on any connected open domain `B`
(`thm:rank1-global` dichotomy):
either (A) every point of `B` admits a local analytic orthogonal vertical
`LineChart` in `Vertical.Models` (plane, sphere, or cylinder) with
automatic arc-to-fibre agreement, OR (B) there is an open dense subset
`D ⊆ B` on which every point admits a local analytic orthogonal vertical
`LineChart` in `TranslationODE.Models` (T3 or T4, nowhere transnormal)
with automatic arc-to-fibre agreement. -/
theorem parabolic_global_dichotomy {B : Set Point} {I : Set ℝ} {a b : Scalar}
    {u : ℝ → Scalar}
    (hsys : Snapshot.System B I a b u) (hi : IsPreconnected I)
    (hm : ∀ x ∈ B, arcRank a b B x = 2)
    (hreg1 : Snapshot.Regime.I.holds a b B) :
    (∀ p ∈ B, ∃ (δ : ℝ) (r s : Scalar) (A' : Labels → Point) (W' V' : Labels → Labels),
      0 < δ ∧ ball p δ ⊆ B ∧
      LineChart (ball p δ) r s A' vertical W' V' ∧
      (∀ y ∈ ball p δ, gradient r y ⬝ᵥ gradient s y = 0) ∧
      (∀ y ∈ ball p δ, V' (pair r s y) 0 = 0) ∧
      Snapshot.System (ball p δ) I r s u ∧
      Vertical.Models p δ r s ∧
      ∀ (J : Set ℝ) (v : ℝ → Scalar), IsOpen J → ClassicalOn (ball p δ) J v →
        ((∀ t ∈ J, basicOnArcs r s (ball p δ) (v t)) ↔
          ∀ t ∈ J, basicOnFibres r s (ball p δ) (v t))) ∨
    (∃ D : Set Point, IsOpen D ∧ D ⊆ B ∧ B ⊆ closure D ∧
      ∀ p ∈ D, ∃ (δ : ℝ) (r s : Scalar) (A' : Labels → Point) (W' V' : Labels → Labels),
        0 < δ ∧ ball p δ ⊆ D ∧
        LineChart (ball p δ) r s A' vertical W' V' ∧
        (∀ y ∈ ball p δ, gradient r y ⬝ᵥ gradient s y = 0) ∧
        (∀ y ∈ ball p δ, V' (pair r s y) 0 = 0) ∧
        Snapshot.System (ball p δ) I r s u ∧
        (∀ y ∈ ball p δ, ¬ Depends r (speed r) y) ∧
        TranslationODE.Models (ball p δ) r s ∧
        ∀ (J : Set ℝ) (v : ℝ → Scalar), IsOpen J → ClassicalOn (ball p δ) J v →
          ((∀ t ∈ J, basicOnArcs r s (ball p δ) (v t)) ↔
            ∀ t ∈ J, basicOnFibres r s (ball p δ) (v t))) := by
  let Z : Set Point := {y ∈ B | TransnormalPoint B I u y}
  let D : Set Point := B \ Z
  have hiff_loc {p : Point} (hp : p ∈ B) := parabolic_local_classification hsys hi hm hreg1 hp
  -- Prove `interior Z` is clopen in `B` by real-analyticity of `∇(speed r) ⨯₃ ∇r`
  by_cases hemp : (interior Z).Nonempty
  · left
    have hclopen : B ⊆ interior Z := by
      have hopen_int : IsOpen (interior Z) := isOpen_interior
      have hopen_compl : IsOpen (B \ interior Z) := by
        apply isOpen_iff_mem_nhds.mpr
        rintro p ⟨hpB,hpnot⟩
        obtain ⟨δ,r,s,A',W',V',hδ,hsubB,hline,horth,_,hsys_loc,_,_⟩ := hiff_loc hpB
        filter_upwards [(open_ball p δ).mem_nhds (mem_ball hδ)] with z hz
        refine ⟨hsubB hz,fun hzint => hpnot ?_⟩
        have hzero_nbhd : ∀ᶠ w in 𝓝 z, gradient (speed r) w ⨯₃ gradient r w = 0 := by
          filter_upwards [isOpen_interior.mem_nhds hzint,(open_ball p δ).mem_nhds hz] with w hw hwB
          exact (transnormalPoint_iff hline hsubB horth hsys_loc hwB).mp (interior_subset hw).2
        have hana : AnalyticOnNhd ℝ (fun w => gradient (speed r) w ⨯₃ gradient r w) (ball p δ) :=
          fun w hw => anaCross (anaGrad (speed_analytic (hline.first w hw))) (anaGrad (hline.first w hw))
        have hall : ∀ w ∈ ball p δ, gradient (speed r) w ⨯₃ gradient r w = 0 :=
          fun w hw => hana.eqOn_zero_of_preconnected_of_eventuallyEq_zero
            (preconnected_ball p δ) hz hzero_nbhd hw
        have hsubZ : ball p δ ⊆ Z := fun w hw =>
          ⟨hsubB hw,(transnormalPoint_iff hline hsubB horth hsys_loc hw).mpr (hall w hw)⟩
        exact mem_interior.mpr ⟨ball p δ,hsubZ,open_ball p δ,mem_ball hδ⟩
      have hinter : (B ∩ interior Z).Nonempty := by
        obtain ⟨z,hz⟩ := hemp; exact ⟨z,(interior_subset hz).1,hz⟩
      have hsub := hsys.conn.subset_left_of_subset_union hopen_int hopen_compl
        disjoint_sdiff_self_right
        (fun x hx => by by_cases h : x ∈ interior Z <;> [exact Or.inl h; exact Or.inr ⟨hx,h⟩])
        hinter
      exact hsub
    intro p hp
    obtain ⟨δ,r,s,A',W',V',hδ,hsubB,hline,horth,hnd,hsys_loc,_,hcoinc⟩ := hiff_loc hp
    have hdep : Depends r (speed r) p := by
      have hn : ∀ y ∈ ball p δ, gradient r y ≠ 0 := fun y hy hz => hline.reg y hy (by simp [hz])
      rw [depends_speed_iff_cross (open_ball p δ) (mem_ball hδ) hline.first hn]
      filter_upwards [(open_ball p δ).mem_nhds (mem_ball hδ)] with y hy
      exact (transnormalPoint_iff hline hsubB horth hsys_loc hy).mp (interior_subset (hclopen (hsubB hy))).2
    exact ⟨δ,r,s,A',W',V',hδ,hsubB,hline,horth,hnd,hsys_loc,
      Vertical.models hline horth hδ hsys_loc (mem_ball hδ) hdep,hcoinc⟩
  · right
    rw [not_nonempty_iff_eq_empty] at hemp
    have hDo : IsOpen D := by
      apply isOpen_iff_mem_nhds.mpr
      rintro p ⟨hpB,hpnot⟩
      obtain ⟨δ,r,s,A',W',V',hδ,hsubB,hline,horth,_,hsys_loc,_,_⟩ := hiff_loc hpB
      have hne : gradient (speed r) p ⨯₃ gradient r p ≠ 0 :=
        fun hz => hpnot ⟨hpB,(transnormalPoint_iff hline hsubB horth hsys_loc (mem_ball hδ)).mpr hz⟩
      have hc : ContinuousAt (fun w => gradient (speed r) w ⨯₃ gradient r w) p :=
        (anaCross (anaGrad (speed_analytic (hline.first p (mem_ball hδ))))
          (anaGrad (hline.first p (mem_ball hδ)))).continuousAt
      filter_upwards [(open_ball p δ).mem_nhds (mem_ball hδ),hc.eventually_ne hne] with z hz hzne
      exact ⟨hsubB hz,fun hZ => hzne ((transnormalPoint_iff hline hsubB horth hsys_loc hz).mp hZ.2)⟩
    have hdense : B ⊆ closure D := by
      intro p hpB
      rw [_root_.mem_closure_iff]
      intro V hVo hpV
      by_contra hnone
      have hsubZ : V ∩ B ⊆ Z := fun z ⟨hzV,hzB⟩ => by
        by_contra hnotZ
        exact hnone ⟨z,hzV,hzB,hnotZ⟩
      have hmem : p ∈ interior Z :=
        mem_interior.mpr ⟨V ∩ B,hsubZ,hVo.inter hsys.dom,⟨hpV,hpB⟩⟩
      rw [hemp] at hmem; exact hmem
    refine ⟨D,hDo,sdiff_subset,hdense,fun p hpD => ?_⟩
    obtain ⟨δ,r,s,A',W',V',hδ,hsubB,hline,horth,hnd,hsys_loc,_,_⟩ := hiff_loc hpD.1
    have hne : gradient (speed r) p ⨯₃ gradient r p ≠ 0 :=
      fun hz => hpD.2 ⟨hpD.1,(transnormalPoint_iff hline hsubB horth hsys_loc (mem_ball hδ)).mpr hz⟩
    let Sgood : Set Point := D ∩ {w ∈ ball p δ | gradient (speed r) w ⨯₃ gradient r w ≠ 0}
    have hSgood_o : IsOpen Sgood := isOpen_iff_mem_nhds.mpr fun z hz =>
      Filter.inter_mem (hDo.mem_nhds hz.1)
        (Filter.inter_mem ((open_ball p δ).mem_nhds hz.2.1)
          ((anaCross (anaGrad (speed_analytic (hline.first z hz.2.1)))
            (anaGrad (hline.first z hz.2.1))).continuousAt.eventually_ne hz.2.2))
    obtain ⟨δ',hδ',hball⟩ := Metric.isOpen_iff.mp hSgood_o p ⟨hpD,mem_ball hδ,hne⟩
    let δ₀ := min δ (δ' / 2)
    have hδ₀ : 0 < δ₀ := lt_min hδ (by linarith)
    have hsub₀ : ball p δ₀ ⊆ ball p δ := ball_mono p hδ₀ (min_le_left _ _)
    have hsubM : ball p δ₀ ⊆ Metric.ball p δ' :=
      (ball_subset_metric p δ₀).trans (Metric.ball_subset_ball (by linarith [min_le_right δ (δ' / 2)]))
    have hsubD : ball p δ₀ ⊆ D := fun z hz => (hball (hsubM hz)).1
    have hne₀ : ∀ z ∈ ball p δ₀, gradient (speed r) z ⨯₃ gradient r z ≠ 0 :=
      fun z hz => (hball (hsubM hz)).2.2
    have hline₀ : LineChart (ball p δ₀) r s A' vertical W' V' :=
      ⟨open_ball p δ₀,fun z hz => hline.first z (hsub₀ hz),
        fun z hz => hline.second z (hsub₀ hz),
        fun z hz => hline.reg z (hsub₀ hz),
        fun z hz => hline.image z (hsub₀ hz),
        fun W hW hWo z hz => hline.varies W (hW.trans hsub₀) hWo z hz⟩
    have horth₀ : ∀ z ∈ ball p δ₀, gradient r z ⬝ᵥ gradient s z = 0 :=
      fun z hz => horth z (hsub₀ hz)
    have hsys₀ : Snapshot.System (ball p δ₀) I r s u :=
      ⟨⟨open_ball p δ₀,fun z hz => hsys_loc.left z (hsub₀ hz),
        fun z hz => hsys_loc.right z (hsub₀ hz),
        fun z hz => hsys_loc.reg z (hsub₀ hz)⟩,
        preconnected_ball p δ₀,hsys_loc.time,
        ⟨fun t ht z hz => hsys_loc.heat.heat t ht z (hsub₀ hz),
         fun t ht z hz => hsys_loc.heat.field t ht z (hsub₀ hz),
         fun t ht z hz => hsys_loc.heat.grad t ht z (hsub₀ hz),
         fun t ht z hz => hsys_loc.heat.lap t ht z (hsub₀ hz)⟩,
        fun t ht x hx y hy z hz =>
          hsys_loc.basic t ht x (hsub₀ hx) y (Snapshot.arc_subset hsub₀ hx hy)
            z (Snapshot.arc_subset hsub₀ hx hz),
        fun z hz => hsys_loc.spans z (hsub₀ hz)⟩
    have hnot_dep : ∀ y ∈ ball p δ₀, ¬ Depends r (speed r) y := by
      intro y hy hd
      have hn : ∀ z ∈ ball p δ₀, gradient r z ≠ 0 := fun z hz hz0 => hline₀.reg z hz (by simp [hz0])
      exact hne₀ y hy ((depends_speed_iff_cross (open_ball p δ₀) hy hline₀.first hn).mp hd).self_of_nhds
    have hmod₀ : TranslationODE.Models (ball p δ₀) r s := by
      obtain ⟨R,a',b',h₀⟩ := Directed.straighten hline₀ horth₀ hnot_dep hsys₀ hi ⟨_,mem_ball hδ₀⟩
      rw [R.pull_ball] at h₀
      have hm' := h₀.1.models_global hδ₀ h₀.2 hi
      have hB : R.act ⁻¹' ball p δ₀ = ball (R.rev.act p) δ₀ := R.pull_ball p δ₀
      have hpre (S : Motion) : (R.comp S).act ⁻¹' ball p δ₀ = S.act ⁻¹' ball (R.rev.act p) δ₀ := by
        ext z; rw [mem_preimage,mem_preimage,Motion.comp_act,← hB]; rfl
      rcases hm' with ⟨S,k,l,C,F,ζ,hF,hs⟩|⟨S,k,θ,hk,hθ,hs⟩
      · exact Or.inl ⟨R.comp S,k,l,C,F,ζ,by rwa [hpre S],fun y hy z hz => by
          rw [hpre S] at hy hz; simpa [Motion.comp_act] using hs y hy z hz⟩
      · exact Or.inr ⟨R.comp S,k,θ,hk,by rwa [hpre S],fun y hy z hz => by
          rw [hpre S] at hy hz; simpa [Motion.comp_act] using hs y hy z hz⟩
    exact ⟨δ₀,r,s,A',W',V',hδ₀,hsubD,hline₀,horth₀,fun y hy => hnd y (hsub₀ hy),
      hsys₀,hnot_dep,hmod₀,
      fun J v hJ hv => Directed.coincide_global hline₀ horth₀ hδ₀ hsys₀ hi hJ hv⟩

end Moving.Spatial.Parabolic
end Heat.Flows
