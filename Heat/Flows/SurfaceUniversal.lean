module

public import Heat.Flows.SurfaceMinimal

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology ContDiff

namespace Snapshot
open Heat.Helmholtz Quadratic

variable {B : Set Point} {I : Set ℝ} {a b : Scalar} {u : ℝ → Scalar}

/-- Any allowed selection `H` as a `Setoid` on `B`. -/
def HSetoid {h : System B I a b u} {H : Point → Point → Prop}
    (hA : IsAllowed h H) : Setoid B where
  r x y := H x.val y.val
  iseqv := ⟨fun x => hA.refl x.val x.property,
    fun hxy => hA.symm _ _ hxy,
    fun h1 h2 => hA.trans _ _ _ h1 h2⟩

/-- Every allowed selection `H` is closed in `B × B`. -/
theorem H_isClosed {h : System B I a b u} {H : Point → Point → Prop}
    (hA : IsAllowed h H) :
    IsClosed {p : B × B | H p.1.val p.2.val} := by
  rw [← isOpen_compl_iff]
  apply isOpen_iff_mem_nhds.mpr
  rintro ⟨⟨x,hx⟩,⟨y,hy⟩⟩ hnot
  by_cases hE : ERel u I B x y
  · have hopen := hA.isClosed_rel x y hE hnot
    have hcont : ContinuousAt (fun p : B × B => (p.1.val,p.2.val)) (⟨x,hx⟩,⟨y,hy⟩) :=
      (continuous_subtypeVal.comp continuous_fst).continuousAt.prodMk
        (continuous_subtypeVal.comp continuous_snd).continuousAt
    exact (hcont.eventually hopen).mono fun p hp hH => hp (hA.sub p.1.val p.2.val hH) hH
  · have hE_open : ∀ᶠ p : B × B in 𝓝 (⟨x,hx⟩,⟨y,hy⟩), ¬ ERel u I B p.1.val p.2.val :=
      (ERel.isClosed h).isOpen_compl.mem_nhds
        (show (⟨x,hx⟩,⟨y,hy⟩) ∈ ({p : B × B | ERel u I B p.1.val p.2.val})ᶜ from hE)
    exact hE_open.mono fun p hp hH => hp (hA.sub p.1.val p.2.val hH)

/-- Every allowed selection `H` has an open quotient map `B → M_H`. -/
theorem H_isOpenMap {h : System B I a b u} {H : Point → Point → Prop}
    (hA : IsAllowed h H) :
    IsOpenMap (Quotient.mk (HSetoid hA)) := by
  apply isOpenMap_quotient_of_plaque
  intro x y hxy
  obtain ⟨σ,hσ,hσx,hσE⟩ := ERel.plaque h (hA.sub x.val y.val hxy)
  have hprod : ContinuousAt (fun z : Point => (z,σ z)) x.val :=
    continuousAt_id.prodMk hσ.continuousAt
  refine ⟨σ,hσx,hσ.continuousAt,?_⟩
  filter_upwards [hσE,hprod.eventually (by dsimp only; rw [hσx]; exact hA.isOpen x.val y.val hxy)]
    with z hzE hzH
  exact ⟨hzE.1,hzE.2.1,hzH hzE⟩

/-- Surface topology for every allowed quotient `M_H = B / H`
(`thm:surfaces(1)-(2)`): Hausdorff, connected, second-countable, and
noncompact whenever `H ⊆ H_q`. -/
theorem MH_topology {h : System B I a b u} {H : Point → Point → Prop}
    (hA : IsAllowed h H) (hne : B.Nonempty) :
    T2Space (Quotient (HSetoid hA)) ∧
    ConnectedSpace (Quotient (HSetoid hA)) ∧
    SecondCountableTopology (Quotient (HSetoid hA)) ∧
    ((∀ x y, H x y → Hq a b B x y) → ¬ CompactSpace (Quotient (HSetoid hA))) := by
  obtain ⟨ht2,hconn,hsec⟩ :=
    quotient_topology_properties h.conn hne (H_isOpenMap hA) (H_isClosed hA)
  exact ⟨ht2,hconn,hsec,fun hsub =>
    quotient_noncompact_of_sub_Hq h.toChart hne (R := HSetoid hA)
      fun x y hxy => (hsub x.val y.val hxy).2.2⟩

/-- Universal local-homeomorphism property of `M₀ = B / H₀`
(`thm:surfaces(1)-(2)`): for every allowed selection `H`, there is a
UNIQUE map `ψ : M₀ → M_H` commuting with the quotient projections from
`B`, and `ψ` is continuous, open, surjective, and locally injective
(hence a local homeomorphism at every point of `M₀`). -/
theorem M0_factors_to_allowed {h : System B I a b u} {H : Point → Point → Prop}
    (hA : IsAllowed h H) :
    ∃! ψ : Quotient (H0Setoid h) → Quotient (HSetoid hA),
      (∀ x : B, ψ (Quotient.mk (H0Setoid h) x) = Quotient.mk (HSetoid hA) x) ∧
      Continuous ψ ∧ IsOpenMap ψ ∧ Function.Surjective ψ ∧
      ∀ q : Quotient (H0Setoid h), ∃ U : Set (Quotient (H0Setoid h)),
        IsOpen U ∧ q ∈ U ∧ InjOn ψ U ∧ IsOpen (ψ '' U) := by
  let ψ : Quotient (H0Setoid h) → Quotient (HSetoid hA) :=
    Quotient.lift (Quotient.mk (HSetoid hA)) fun x y hxy => Quotient.sound (hxy H hA)
  have hψ_cont : Continuous ψ := continuous_quotient_mk'.quotient_lift _
  have hψ_open : IsOpenMap ψ := by
    intro U hU
    rw [isOpen_coinduced] at hU
    have heq : ψ '' U = Quotient.mk (HSetoid hA) '' (Quotient.mk (H0Setoid h) ⁻¹' U) := by
      ext q; constructor
      · rintro ⟨q',hq',rfl⟩
        obtain ⟨x,rfl⟩ := Quotient.exists_rep q'
        exact ⟨x,hq',rfl⟩
      · rintro ⟨x,hx,rfl⟩
        exact ⟨Quotient.mk (H0Setoid h) x,hx,rfl⟩
    rw [heq]
    exact H_isOpenMap hA _ hU
  have hψ_surj : Function.Surjective ψ := fun q => by
    obtain ⟨x,rfl⟩ := Quotient.exists_rep q
    exact ⟨Quotient.mk (H0Setoid h) x,rfl⟩
  have hψ_locinj : ∀ q : Quotient (H0Setoid h), ∃ U : Set (Quotient (H0Setoid h)),
      IsOpen U ∧ q ∈ U ∧ InjOn ψ U ∧ IsOpen (ψ '' U) := by
    intro q
    obtain ⟨x,rfl⟩ := Quotient.exists_rep q
    obtain ⟨t₁,ht₁,t₂,ht₂,U₀,W₀,hU₀o,_,hxU₀,hU₀B,_,hU₀W,_⟩ := h.local_factor x.property
    let S₀ : Set Point := {z ∈ B | regular (u t₁) (u t₂) z}
    have hS₀o : IsOpen S₀ := isOpen_iff_mem_nhds.mpr fun z hz =>
      Filter.inter_mem (h.dom.mem_nhds hz.1)
        ((anaTangent (h.analytic t₁ ht₁ z hz.1) (h.analytic t₂ ht₂ z hz.1)).continuousAt.eventually_ne hz.2)
    have hch₀ : Chart S₀ (u t₁) (u t₂) :=
      ⟨hS₀o,fun z hz => (h.analytic t₁ ht₁ z hz.1).contDiffAt,
        fun z hz => (h.analytic t₂ ht₂ z hz.1).contDiffAt,fun _ hz => hz.2⟩
    obtain ⟨N,hN,hN_same⟩ := hch₀.near_diagonal ⟨x.property,(hU₀W x.val hxU₀).1⟩
    obtain ⟨W,hW_sub,hWo,hxW⟩ := mem_nhds_iff.mp (Filter.inter_mem (hU₀o.mem_nhds hxU₀) hN)
    let WB : Set B := Subtype.val ⁻¹' W
    have hWBo : IsOpen WB := continuous_subtypeVal.isOpen_preimage W hWo
    let U : Set (Quotient (H0Setoid h)) := Quotient.mk (H0Setoid h) '' WB
    have hUo : IsOpen U := H0_isOpenMap h WB hWBo
    refine ⟨U,hUo,⟨x,hxW,rfl⟩,?_,hψ_open U hUo⟩
    rintro _ ⟨z₁,hz₁,rfl⟩ _ ⟨z₂,hz₂,rfl⟩ heq
    have hH : H z₁.val z₂.val := Quotient.exact heq
    have hE : ERel u I B z₁.val z₂.val := hA.sub z₁.val z₂.val hH
    have hz₁U₀ : z₁.val ∈ U₀ := (hW_sub hz₁).1
    have hpair : pair (u t₁) (u t₂) z₁.val = pair (u t₁) (u t₂) z₂.val :=
      (hE.switch_pair h ht₁ ht₂ (hU₀W z₁.val hz₁U₀).1).2.1
    have harc_u : z₂.val ∈ arc (u t₁) (u t₂) S₀ z₁.val :=
      hN_same z₁.val (hW_sub hz₁).2 z₂.val (hW_sub hz₂).2 hpair
    have hch := h.toChart.change (h.smooth ht₁) (h.smooth ht₂) (h.basic t₁ ht₁)
      (h.basic t₂ ht₂) z₁.property (hU₀W z₁.val hz₁U₀).1
    have harc_ab : z₂.val ∈ arc a b B z₁.val := by
      rw [hch.1]
      exact Snapshot.arc_subset (fun _ (hw : _ ∈ S₀) => hw.1)
        ⟨z₁.property,(hU₀W z₁.val hz₁U₀).1⟩ harc_u
    exact Quotient.sound ((H0_isAllowed h).arc_sub z₁.property harc_ab)
  refine ⟨ψ,⟨fun _ => rfl,hψ_cont,hψ_open,hψ_surj,hψ_locinj⟩,fun ψ' hψ' => ?_⟩
  funext q
  obtain ⟨x,rfl⟩ := Quotient.exists_rep q
  exact hψ'.1 x

end Snapshot
end Heat.Flows
