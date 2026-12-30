module

public import Heat.Flows.SurfaceGlobal

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology ContDiff

namespace Snapshot
open Heat.Helmholtz Quadratic

variable {B : Set Point} {I : Set ℝ} {a b : Scalar} {u : ℝ → Scalar}

/-- Every point `y` sufficiently close to `x` on the same local regular
arc of `(a, b)` satisfies `ERel u I B x y`. -/
private lemma ERel_of_arc_near (h : System B I a b u) {x : Point} (hx : x ∈ B) :
    ∀ᶠ y in 𝓝 x, y ∈ arc a b B x → ERel u I B x y := by
  obtain ⟨t₁,ht₁,t₂,ht₂,U,W,hUo,hWo,hxU,hUB,hpW,hUW,hfac⟩ := h.local_factor hx
  filter_upwards [hUo.mem_nhds hxU] with y hyU hyarc
  have hpair : pair (u t₁) (u t₂) x = pair (u t₁) (u t₂) y :=
    pair_eq_iff.mpr
      ⟨h.basic t₁ ht₁ x hx x (mem_arc a b hx) y hyarc,
       h.basic t₂ ht₂ x hx x (mem_arc a b hx) y hyarc⟩
  exact ⟨hx,hUB hyU,t₁,ht₁,t₂,ht₂,U,U,W,hUo,hUo,hWo,hxU,hyU,hUB,hUB,hpair,hpW,hUW,hUW,
    fun t ht => let ⟨f,hf,he⟩ := hfac t ht; ⟨f,hf,he,he⟩⟩

/-- Every allowed selection `H ⊆ E_rel` automatically identifies every
connected fibre arc `arc a b B x` of `Chart B a b` (`thm:surfaces(1)`). -/
theorem IsAllowed.arc_sub {h : System B I a b u} {H : Point → Point → Prop}
    (hA : IsAllowed h H) {x y : Point} (hx : x ∈ B) (hy : y ∈ arc a b B x) :
    H x y := by
  by_contra hnot
  let A : Set Point := arc a b B x
  have hconn : IsPreconnected A := isPreconnected_connectedComponentIn
  let S : Set Point := {z ∈ A | H x z}
  have hS_step {z : Point} (hz : z ∈ A) :
      ∀ᶠ w in 𝓝 z, w ∈ A → H z w := by
    have hzB : z ∈ B := (on_arc hz).1
    have hprod : ContinuousAt (fun w : Point => (z,w)) z :=
      continuousAt_const.prodMk continuousAt_id
    filter_upwards [ERel_of_arc_near h hzB,
      hprod.eventually (hA.isOpen z z (hA.refl z hzB))] with w hE hO hwA
    have hzw_arc : w ∈ arc a b B z := by
      have hfib : fibre a b B z = fibre a b B x := by
        ext q
        exact and_congr_right fun _ =>
          and_congr
            ⟨fun ha => ha.trans (on_arc hz).2.1,fun ha => ha.trans (on_arc hz).2.1.symm⟩
            ⟨fun hb => hb.trans (on_arc hz).2.2,fun hb => hb.trans (on_arc hz).2.2.symm⟩
      have heq : arc a b B z = arc a b B x := by
        change connectedComponentIn (fibre a b B z) z = connectedComponentIn (fibre a b B x) x
        rw [hfib]; exact (connectedComponentIn_eq hz).symm
      rwa [heq]
    exact hO (hE hzw_arc)
  let O₁ : Set Point := ⋃ z ∈ S, interior {w : Point | w ∈ A → H z w}
  let O₂ : Set Point := ⋃ z ∈ A \ S, interior {w : Point | w ∈ A → H z w}
  have hO₁ : IsOpen O₁ := isOpen_biUnion fun _ _ => isOpen_interior
  have hO₂ : IsOpen O₂ := isOpen_biUnion fun _ _ => isOpen_interior
  have hO₁_mem {w : Point} (hwA : w ∈ A) (hw1 : w ∈ O₁) : H x w := by
    simp only [O₁,mem_iUnion,exists_prop] at hw1
    obtain ⟨z,hzS,hzw⟩ := hw1
    exact hA.trans x z w hzS.2 (interior_subset hzw hwA)
  have hO₂_mem {w : Point} (hwA : w ∈ A) (hw2 : w ∈ O₂) : ¬ H x w := by
    simp only [O₂,mem_iUnion,exists_prop] at hw2
    obtain ⟨z,hzC,hzw⟩ := hw2
    intro hwH
    exact hzC.2 ⟨hzC.1,hA.trans x w z hwH (hA.symm z w (interior_subset hzw hwA))⟩
  have hcover : A ⊆ O₁ ∪ O₂ := by
    intro w hwA
    by_cases hH : H x w
    · left; simp only [O₁,mem_iUnion,exists_prop]
      exact ⟨w,⟨hwA,hH⟩,mem_interior_iff_mem_nhds.mpr (hS_step hwA)⟩
    · right; simp only [O₂,mem_iUnion,exists_prop]
      exact ⟨w,⟨hwA,fun hs => hH hs.2⟩,mem_interior_iff_mem_nhds.mpr (hS_step hwA)⟩
  have hne1 : (A ∩ O₁).Nonempty :=
    ⟨x,mem_arc a b hx,by
      simp only [O₁,mem_iUnion,exists_prop]
      exact ⟨x,⟨mem_arc a b hx,hA.refl x hx⟩,mem_interior_iff_mem_nhds.mpr (hS_step (mem_arc a b hx))⟩⟩
  have hne2 : (A ∩ O₂).Nonempty :=
    ⟨y,hy,by
      simp only [O₂,mem_iUnion,exists_prop]
      exact ⟨y,⟨hy,fun hs => hnot hs.2⟩,mem_interior_iff_mem_nhds.mpr (hS_step hy)⟩⟩
  obtain ⟨w,hwA,hw1,hw2⟩ := hconn O₁ O₂ hO₁ hO₂ hcover hne1 hne2
  exact hO₂_mem hwA hw2 (hO₁_mem hwA hw1)

/-- The least allowed selection `H₀ = ⋂ {H | IsAllowed h H}` is itself
an allowed selection (`thm:surfaces(1)`). -/
theorem H0_isAllowed (h : System B I a b u) : IsAllowed h (H0 h) := by
  have hE_all : IsAllowed h (ERel u I B) :=
    ⟨fun _ _ hh => hh,fun _ hz => ERel.refl h hz,
     fun _ _ hh => hh.symm,fun _ _ _ h1 h2 => h1.trans h h2,
     fun _ _ _ => Eventually.of_forall fun _ hh => hh,
     fun _ _ hr hnr => (hnr hr).elim⟩
  refine ⟨fun _ _ h0 => h0 _ hE_all,
    fun x hx _ hA => hA.refl x hx,
    fun x y h0 H hA => hA.symm x y (h0 H hA),
    fun x y z h1 h2 H hA => hA.trans x y z (h1 H hA) (h2 H hA),?_,?_⟩
  · intro x y h0
    have hxy : ERel u I B x y := h0 _ hE_all
    obtain ⟨hx,hy,t₁,ht₁,t₂,ht₂,U,V,W,hUo,hVo,hWo,hxU,hyV,hUB,hVB,hp,hpW,hUW,hVW,hfac⟩ := hxy
    obtain ⟨τ,hτ,hτy,hτr⟩ := analytic_pair_section
      (h.analytic t₁ ht₁ y hy) (h.analytic t₂ ht₂ y hy) (hVW y hyV).1
    let σ : Point → Point := τ ∘ pair (u t₁) (u t₂)
    have hσ_ana : AnalyticAt ℝ σ x :=
      AnalyticAt.comp (g := τ) (f := pair (u t₁) (u t₂))
        (by rwa [hp])
        ((contDiffAt_pi.mpr fun i => by
          fin_cases i
          · exact (h.analytic t₁ ht₁ x hx).contDiffAt (n := ω)
          · exact (h.analytic t₂ ht₂ x hx).contDiffAt (n := ω)).analyticAt)
    have hσx : σ x = y := by simp [σ,hp,hτy]
    let U₀ : Set Point := {z ∈ B | regular (u t₁) (u t₂) z}
    have hU₀o : IsOpen U₀ := isOpen_iff_mem_nhds.mpr fun z hz =>
      Filter.inter_mem (h.dom.mem_nhds hz.1)
        ((anaTangent (h.analytic t₁ ht₁ z hz.1) (h.analytic t₂ ht₂ z hz.1)).continuousAt.eventually_ne hz.2)
    have hch₀ : Chart U₀ (u t₁) (u t₂) :=
      ⟨hU₀o,fun z hz => (h.analytic t₁ ht₁ z hz.1).contDiffAt,
        fun z hz => (h.analytic t₂ ht₂ z hz.1).contDiffAt,fun _ hz => hz.2⟩
    obtain ⟨Ny,hNy,hNy_same⟩ := hch₀.near_diagonal ⟨hy,(hVW y hyV).1⟩
    obtain ⟨Vy,hVy_sub,hVy_o,hyVy⟩ := mem_nhds_iff.mp (Filter.inter_mem (hVo.mem_nhds hyV) hNy)
    have hpc := pair_continuous (h.analytic t₁ ht₁ x hx).continuousAt
      (h.analytic t₂ ht₂ x hx).continuousAt
    have hgoodX : ∀ᶠ z in 𝓝 x, z ∈ U ∧ σ z ∈ Vy ∧ AnalyticAt ℝ σ z ∧
        (pair (u t₁) (u t₂) ∘ τ) (pair (u t₁) (u t₂) z) = pair (u t₁) (u t₂) z :=
      Filter.Eventually.and (hUo.mem_nhds hxU)
        (Filter.Eventually.and
          (hσ_ana.continuousAt.eventually (by rw [hσx]; exact hVy_o.mem_nhds hyVy))
          (Filter.Eventually.and hσ_ana.eventually_analyticAt
            (hpc.eventually (by rwa [hp] : ∀ᶠ q in 𝓝 (pair (u t₁) (u t₂) x),
              (pair (u t₁) (u t₂) ∘ τ) q = id q))))
    obtain ⟨Ox,hOx_sub,hOx_o,hxOx⟩ := mem_nhds_iff.mp hgoodX
    obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp hOx_o x hxOx
    let Ux : Set Point := Metric.ball x r
    have hplaque_H0 {z : Point} (hz : z ∈ Ux) : H0 h z (σ z) := by
      intro H hA
      by_contra hnotH
      have hER (w : Point) (hw : w ∈ Ux) : ERel u I B w (σ w) := by
        obtain ⟨hwU,hwVy,_,hweq⟩ := hOx_sub (hball hw)
        exact ⟨hUB hwU,hVB (hVy_sub hwVy).1,t₁,ht₁,t₂,ht₂,U,V,W,hUo,hVo,hWo,
          hwU,(hVy_sub hwVy).1,hUB,hVB,hweq.symm,(hUW w hwU).2,hUW,hVW,hfac⟩
      let Q₁ : Set Point := {w ∈ Ux | H w (σ w)}
      let Q₂ : Set Point := {w ∈ Ux | ¬ H w (σ w)}
      have hQ₁ : IsOpen Q₁ := isOpen_iff_mem_nhds.mpr fun w hw => by
        have hcont : ContinuousAt (fun p : Point => (p,σ p)) w :=
          continuousAt_id.prodMk (hOx_sub (hball hw.1)).2.2.1.continuousAt
        filter_upwards [Metric.isOpen_ball.mem_nhds hw.1,
          hcont.eventually (hA.isOpen w (σ w) hw.2)] with p hp hO
        exact ⟨hp,hO (hER p hp)⟩
      have hQ₂ : IsOpen Q₂ := isOpen_iff_mem_nhds.mpr fun w hw => by
        have hcont : ContinuousAt (fun p : Point => (p,σ p)) w :=
          continuousAt_id.prodMk (hOx_sub (hball hw.1)).2.2.1.continuousAt
        filter_upwards [Metric.isOpen_ball.mem_nhds hw.1,
          hcont.eventually (hA.isClosed_rel w (σ w) (hER w hw.1) hw.2)] with p hp hC
        exact ⟨hp,hC (hER p hp)⟩
      have hcov : Ux ⊆ Q₁ ∪ Q₂ := fun w hw =>
        (em (H w (σ w))).elim (fun h1 => Or.inl ⟨hw,h1⟩) (fun h2 => Or.inr ⟨hw,h2⟩)
      have hxQ1 : x ∈ Q₁ := ⟨Metric.mem_ball_self hr,by rw [hσx]; exact h0 H hA⟩
      obtain ⟨w,_,hw1,hw2⟩ := (convex_ball x r).isPreconnected Q₁ Q₂ hQ₁ hQ₂ hcov
        ⟨x,Metric.mem_ball_self hr,hxQ1⟩ ⟨z,hz,hz,hnotH⟩
      exact hw2.2 hw1.2
    filter_upwards [(Metric.isOpen_ball.prod hVy_o).mem_nhds ⟨Metric.mem_ball_self hr,hyVy⟩]
      with p ⟨hp1,hp2⟩ hrel
    obtain ⟨hp1U,hσp1Vy,_,hσeq⟩ := hOx_sub (hball hp1)
    have hpair12 : pair (u t₁) (u t₂) p.1 = pair (u t₁) (u t₂) p.2 :=
      (hrel.switch_pair h ht₁ ht₂ (hUW p.1 hp1U).1).2.1
    have hpair_σ2 : pair (u t₁) (u t₂) (σ p.1) = pair (u t₁) (u t₂) p.2 :=
      hσeq.trans hpair12
    have hσV : σ p.1 ∈ V := (hVy_sub hσp1Vy).1
    have hp2V : p.2 ∈ V := (hVy_sub hp2).1
    have harc_u : p.2 ∈ arc (u t₁) (u t₂) U₀ (σ p.1) :=
      hNy_same (σ p.1) (hVy_sub hσp1Vy).2 p.2 (hVy_sub hp2).2 hpair_σ2
    have hch := h.toChart.change (h.smooth ht₁) (h.smooth ht₂) (h.basic t₁ ht₁)
      (h.basic t₂ ht₂) (hVB hσV) (hVW (σ p.1) hσV).1
    have harc_ab : p.2 ∈ arc a b B (σ p.1) := by
      rw [hch.1]
      exact Snapshot.arc_subset (fun _ (hw : _ ∈ U₀) => hw.1) ⟨hVB hσV,(hVW (σ p.1) hσV).1⟩ harc_u
    intro H hA
    exact hA.trans p.1 (σ p.1) p.2 (hplaque_H0 hp1 H hA) (hA.arc_sub (hVB hσV) harc_ab)
  · intro x y hrel hnot
    simp only [H0,not_forall] at hnot
    obtain ⟨H,hA,hnotH⟩ := hnot
    exact (hA.isClosed_rel x y hrel hnotH).mono fun _ hp hr h0 => hp hr (h0 H hA)

/-- The least allowed selection `H₀` as a `Setoid` on `B`. -/
def H0Setoid (h : System B I a b u) : Setoid B where
  r x y := H0 h x.val y.val
  iseqv := ⟨fun x => (H0_isAllowed h).refl x.val x.property,
    fun hxy => (H0_isAllowed h).symm _ _ hxy,
    fun h1 h2 => (H0_isAllowed h).trans _ _ _ h1 h2⟩

/-- `H₀` is closed in `B × B` (`thm:surfaces(1)`). -/
theorem H0_isClosed (h : System B I a b u) :
    IsClosed {p : B × B | H0 h p.1.val p.2.val} := by
  rw [← isOpen_compl_iff]
  apply isOpen_iff_mem_nhds.mpr
  rintro ⟨⟨x,hx⟩,⟨y,hy⟩⟩ hnot
  by_cases hE : ERel u I B x y
  · have hopen := (H0_isAllowed h).isClosed_rel x y hE hnot
    have hcont : ContinuousAt (fun p : B × B => (p.1.val,p.2.val)) (⟨x,hx⟩,⟨y,hy⟩) :=
      (continuous_subtypeVal.comp continuous_fst).continuousAt.prodMk
        (continuous_subtypeVal.comp continuous_snd).continuousAt
    exact (hcont.eventually hopen).mono fun p hp h0 =>
      hp ((H0_isAllowed h).sub p.1.val p.2.val h0) h0
  · have hE_open : ∀ᶠ p : B × B in 𝓝 (⟨x,hx⟩,⟨y,hy⟩), ¬ ERel u I B p.1.val p.2.val :=
      (ERel.isClosed h).isOpen_compl.mem_nhds
        (show (⟨x,hx⟩,⟨y,hy⟩) ∈ ({p : B × B | ERel u I B p.1.val p.2.val})ᶜ from hE)
    exact hE_open.mono fun p hp h0 => hp ((H0_isAllowed h).sub p.1.val p.2.val h0)

/-- The quotient map `B → M₀ = B / H₀` is an open map (`thm:surfaces(1)`). -/
theorem H0_isOpenMap (h : System B I a b u) :
    IsOpenMap (Quotient.mk (H0Setoid h)) := by
  apply isOpenMap_quotient_of_plaque
  intro x y hxy
  obtain ⟨σ,hσ,hσx,hσE⟩ := ERel.plaque h ((H0_isAllowed h).sub x.val y.val hxy)
  have hprod : ContinuousAt (fun z : Point => (z,σ z)) x.val :=
    continuousAt_id.prodMk hσ.continuousAt
  refine ⟨σ,hσx,hσ.continuousAt,?_⟩
  filter_upwards [hσE,hprod.eventually (by dsimp only; rw [hσx]; exact (H0_isAllowed h).isOpen x.val y.val hxy)]
    with z hzE hzH
  exact ⟨hzE.1,hzE.2.1,hzH hzE⟩

/-- Complete non-Richards topological and étale surface structure of
`M₀ = B / H₀` (`thm:surfaces(1)-(2)`): `M₀` is Hausdorff, connected,
second-countable, noncompact, and the label map `q = (a, b)` descends to
a continuous open locally injective map `M₀ → Labels` onto `q(B)`
(so every point of `M₀` has an open chart homeomorphic to an open subset
of `ℝ²`). -/
theorem M0_etale_surface (h : System B I a b u) (hne : B.Nonempty)
    (hfac : ∀ t ∈ I, basicOnFibres a b B (u t)) :
    T2Space (Quotient (H0Setoid h)) ∧
    ConnectedSpace (Quotient (H0Setoid h)) ∧
    SecondCountableTopology (Quotient (H0Setoid h)) ∧
    ¬ CompactSpace (Quotient (H0Setoid h)) ∧
    ∃ φ : Quotient (H0Setoid h) → Labels,
      Continuous φ ∧ IsOpenMap φ ∧
      (∀ x : B, φ (Quotient.mk (H0Setoid h) x) = pair a b x.val) ∧
      range φ = pair a b '' B ∧
      ∀ q : Quotient (H0Setoid h), ∃ U : Set (Quotient (H0Setoid h)),
        IsOpen U ∧ q ∈ U ∧ InjOn φ U ∧ IsOpen (φ '' U) := by
  have hopen := H0_isOpenMap h
  have hclosed := H0_isClosed h
  obtain ⟨ht2,hconn,hsec⟩ := quotient_topology_properties h.conn hne hopen hclosed
  have hnoncomp := quotient_noncompact_of_sub_Hq h.toChart hne (R := H0Setoid h)
    fun x y hxy => (H0_sub_Hq h hfac x.val y.val hxy).2.2
  let f : B → Labels := fun x => pair a b x.val
  have hf_cont : Continuous f := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact continuous_iff_continuousAt.mpr fun x =>
        (h.left x.val x.property).continuousAt.comp continuous_subtypeVal.continuousAt
    · exact continuous_iff_continuousAt.mpr fun x =>
        (h.right x.val x.property).continuousAt.comp continuous_subtypeVal.continuousAt
  let φ : Quotient (H0Setoid h) → Labels :=
    Quotient.lift f fun x y hxy => (H0_sub_Hq h hfac x.val y.val hxy).2.2
  have hφ_cont : Continuous φ := hf_cont.quotient_lift _
  have hφ_open : IsOpenMap φ := by
    intro U hU
    rw [isOpen_coinduced] at hU
    obtain ⟨W,hWo,hWeq⟩ := isOpen_induced_iff.mp hU
    have him : φ '' U = pair a b '' (W ∩ B) := by
      ext v; constructor
      · rintro ⟨q,hqU,rfl⟩
        obtain ⟨x,rfl⟩ := Quotient.exists_rep q
        have hxW : x.val ∈ W := by
          change x ∈ (Subtype.val : B → Point) ⁻¹' W; rw [hWeq]; exact hqU
        exact ⟨x.val,⟨hxW,x.property⟩,rfl⟩
      · rintro ⟨x,⟨hxW,hxB⟩,rfl⟩
        refine ⟨Quotient.mk (H0Setoid h) ⟨x,hxB⟩,?_,rfl⟩
        change (⟨x,hxB⟩ : B) ∈ @Quotient.mk' B (H0Setoid h) ⁻¹' U
        rw [← hWeq]; exact hxW
    rw [him]
    exact h.pair_open_map (hWo.inter h.dom) inter_subset_right
  have hrange : range φ = pair a b '' B := by
    ext v; constructor
    · rintro ⟨q,rfl⟩
      obtain ⟨x,rfl⟩ := Quotient.exists_rep q
      exact ⟨x.val,x.property,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨Quotient.mk (H0Setoid h) ⟨x,hx⟩,rfl⟩
  refine ⟨ht2,hconn,hsec,hnoncomp,φ,hφ_cont,hφ_open,fun _ => rfl,hrange,fun q => ?_⟩
  obtain ⟨x,rfl⟩ := Quotient.exists_rep q
  obtain ⟨N,hN,hN_same⟩ := h.toChart.near_diagonal x.property
  obtain ⟨W,hW_sub,hWo,hxW⟩ := mem_nhds_iff.mp (Filter.inter_mem (h.dom.mem_nhds x.property) hN)
  let WB : Set B := Subtype.val ⁻¹' W
  have hWBo : IsOpen WB := continuous_subtypeVal.isOpen_preimage W hWo
  let U : Set (Quotient (H0Setoid h)) := Quotient.mk (H0Setoid h) '' WB
  have hUo : IsOpen U := hopen WB hWBo
  refine ⟨U,hUo,⟨x,hxW,rfl⟩,?_,hφ_open U hUo⟩
  rintro _ ⟨z₁,hz₁,rfl⟩ _ ⟨z₂,hz₂,rfl⟩ heq
  have harc : z₂.val ∈ arc a b B z₁.val :=
    hN_same z₁.val (hW_sub hz₁).2 z₂.val (hW_sub hz₂).2 heq
  exact Quotient.sound ((H0_isAllowed h).arc_sub z₁.property harc)

end Snapshot
end Heat.Flows
